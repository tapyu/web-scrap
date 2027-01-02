"""Collect public notices (editais) and news from UFC-related websites.

Sources:
    - PROGEP/UFC editais: https://progep.ufc.br/pt/concursos-e-processo-seletivo/editais/
    - PROGRAD/UFC editais: https://prograd.ufc.br/pt/editais-e-resultados/
    - PRPPG/UFC editais: https://prppg.ufc.br/pt/editais/
    - DETI/UFC news: https://deti.ufc.br/pt/category/noticias/
    - PPGETI/UFC news: https://ppgeti.ufc.br/pt/category/noticias/
    - LESC: https://www.lesc-lab.com.br/
    - GTEL open calls: https://gtel.ufc.br/inscricoes-abertas/
    - FCPC Central de Concursos: https://centraldeconcursos.fcpc.ufc.br/
    - UNILAB professor efetivo editais: https://unilab.edu.br/concurso-professor-efetivo/
    - IFCE "Trabalhe no IFCE" selections: https://portal.ifce.edu.br/processos-seletivos/buscar/?tipo=3
    - UFCA professor editais: https://www.ufca.edu.br/admissao/concursos-e-selecoes/docentes/
    - INPE open opportunities: https://www.gov.br/inpe/pt-br/assuntos/anuncio-de-oportunidades/abertos
    - LNA (Laboratório Nacional de Astrofísica) opportunities: https://www.gov.br/lna/pt-br/assuntos/oportunidades
    - CTI Renato Archer PCI editais: https://www.gov.br/cti/pt-br/programas-de-bolsas/pci/editais
    - CTI Renato Archer editais: https://www.gov.br/cti/pt-br/assuntos/editais
    - FAIFCE (IFCE foundation) scholarship editais: https://faifce.ifce.edu.br/editais-bolsas/
    - FIEC (SENAI, SESI, IEL) job openings: https://fiec.selecty.com.br/search
    - Instituto Atlântico job openings: https://atlantico.inhire.app/vagas
    - FUNCAP editais: https://montenegro.funcap.ce.gov.br/sugba/script/con_edt_externo7.php?cnpj=00078007000126
    - Insight Lab/UFC open positions: https://www.insightlab.ufc.br/vagas/
    - GREat/UFC open positions: https://www.great.ufc.br/vagas/
    - UECE/FUNECE professor and researcher selections, run by the CEV: https://www.cev.uece.br/
    - Diário Oficial da União, sections 1 and 3: https://www.in.gov.br/leiturajornal?secao=do1&data=DD-MM-AAAA

The WordPress sites (PROGEP, PROGRAD, DETI, PPGETI, LESC, FAIFCE) are read through their RSS
feeds. PRPPG, GTEL, UNILAB and IFCE keep their notices on a static page, which is parsed as
HTML. Insight Lab's positions page is parsed as HTML too, reading only its "Vagas Abertas" tab,
and each open position's page is read for its profile, deadline and edital (the site's RSS
feed has news, not positions). GREat's positions page is parsed as HTML, reading only its
"Vagas Abertas" tab. The CEV (UECE) runs concursos for many bodies (vestibular, police, SEDUC,
city halls); its professor categories' RSS feeds and its main feed, filtered to UECE/FUNECE
professor and researcher selections, are read, along with the concursos listed on its home page,
so a concurso is still found after its posts leave the feeds. INPE lists its open scholarships and selections on a gov.br (Plone) page, whose
first page (newest 20 items) is parsed as HTML. LNA lists its calls in a gov.br (Plone) table,
not in date order; the calls changed in the last year are kept and each one's page is read. CTI Renato Archer lists its editais as
documents grouped by process on two gov.br pages, and FUNCAP lists its editais' documents
grouped by edital on one Plataforma Montenegro page: both are parsed as HTML; its main PCI page
(https://www.gov.br/cti/pt-br/programas-de-bolsas/pci) only shows the PCI editais page in a
tab. The Diário Oficial da União embeds each day's section as JSON in its reading page. From
its ~500 daily items, section 1 keeps acts that anticipate a concurso before its edital
(authorizations of concursos or of filling positions, creation or distribution of positions
and vacancies) and professor/researcher selections; from its ~2,500 daily items, section 3 keeps
editais of concursos and selections for professor, researcher, tecnologista, engineer, technician
and science-and-technology analyst positions. ITA (www.ita.br) sits behind a Cloudflare
challenge that refuses scripts, so its concursos for professor, researcher, tecnologista and
technician are caught in section 3 of the Diário Oficial instead. No filter by state or field is applied here. The FCPC, FIEC (Selecty) and Instituto Atlântico (InHire) sites are JavaScript apps, so their
public JSON APIs are queried directly. UFCA lists
its editais as WordPress subpages, which are read through the WordPress REST API.

Every collected notice is kept in a SQLite database, keyed by its link, so notices that
leave a feed are not lost and new ones can be told apart from those already seen.
"""

import argparse
import json
import os
import re
import sqlite3
import ssl
import sys
import tempfile
import unicodedata
from dataclasses import dataclass
from datetime import date, datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from urllib.parse import quote, urljoin, urlparse
from xml.etree import ElementTree

import certifi
import requests
from bs4 import BeautifulSoup, Tag

PROGEP_EDITAIS_URL = "https://progep.ufc.br/pt/concursos-e-processo-seletivo/editais/"
PROGRAD_EDITAIS_FEED_URL = "https://prograd.ufc.br/pt/category/editais-e-resultados/feed/"
PRPPG_EDITAIS_URL = "https://prppg.ufc.br/pt/editais/"
DETI_NEWS_FEED_URL = "https://deti.ufc.br/pt/category/noticias/feed/"
PPGETI_NEWS_FEED_URL = "https://ppgeti.ufc.br/pt/category/noticias/feed/"
GTEL_OPEN_CALLS_URL = "https://gtel.ufc.br/inscricoes-abertas/"
# Unstable sites: when they are down (timeout, connection failure or 5xx server error), this is
# logged as a warning and does not fail the run.
SOURCES_WITH_IGNORED_OUTAGES = {"gtel", "fcpc"}
# Stored labels of the sources whose label is not their upper-cased name (see delete_old_notices).
SOURCE_LABELS = {"atlantico": "Atlântico", "insightlab": "Insight Lab", "great": "GREat"}
LESC_FEED_URL = "https://www.lesc-lab.com.br/feed/"
FAIFCE_EDITAIS_FEED_URL = "https://faifce.ifce.edu.br/editais-bolsas/feed/"
FCPC_API_URL = "https://api.fcpc.adsr.com.br/candidate-area/selective-process/"
FCPC_PROCESS_PAGE_URL = "https://centraldeconcursos.fcpc.ufc.br/processo-seletivo/informacoes/{process_id}"
UNILAB_PROFESSOR_EDITAIS_URL = "https://unilab.edu.br/concurso-professor-efetivo/"
# UNILAB has campuses in Ceará and in Bahia (Campus dos Malês, in São Francisco do Conde).
# Only the Ceará ones matter, so study sectors whose address names the Bahia campus are dropped.
UNILAB_BAHIA_CAMPUS_PATTERN = re.compile(r"Malês|São Francisco do Conde|Bahia")
IFCE_SELECTIONS_URL = "https://portal.ifce.edu.br/processos-seletivos/buscar/?tipo=3"
UFCA_PAGES_API_URL = "https://www.ufca.edu.br/wp-json/wp/v2/pages"
UFCA_PROFESSOR_PAGE_ID = 3578  # https://www.ufca.edu.br/admissao/concursos-e-selecoes/docentes/
UFCA_CURRENT_EDITAIS_TITLE = "Editais Vigentes"
INPE_OPPORTUNITIES_URL = "https://www.gov.br/inpe/pt-br/assuntos/anuncio-de-oportunidades/abertos"
LNA_OPPORTUNITIES_URL = "https://www.gov.br/lna/pt-br/assuntos/oportunidades"
# The LNA list goes back to 2020: only items modified in the last year are kept.
LNA_DAYS_TO_KEEP = 365
# An old page inside the list, with the positions of 2020 to 2022.
LNA_OLD_OPPORTUNITIES_URL = "https://www.gov.br/lna/pt-br/assuntos/oportunidades/oportunidades"
# Run on the normalized title (see normalize_for_matching): director selections and
# undergraduate research (IC) scholarships are skipped.
LNA_SKIPPED_TITLE_PATTERN = re.compile(r"diretor|\bic\b|iniciacao cientifica")
LNA_REGISTRATION_PATTERN = re.compile(
    r"inscri[çc][õo]es[^.]{0,40}?\bde (\d{2}/\d{2}/\d{4}) a (\d{2}/\d{2}/\d{4})", re.IGNORECASE
)
DOU_SECTION_URL = "https://www.in.gov.br/leiturajornal?secao={section}&data={date}"  # date as DD-MM-YYYY
DOU_SECTIONS = {"do1": "DOU - Seção 1", "do3": "DOU - Seção 3"}
DOU_ARTICLE_URL = "https://www.in.gov.br/web/dou/-/{url_title}"
# Days read on each run, today included: covers the whole week between weekly runs.
DOU_DAYS_TO_READ = 7
# The patterns below run on the item's title, opening text and issuing body (hierarchyStr), in
# lower case and without accents (see normalize_for_matching), so "Concurso Público" and
# "CONCURSOS PUBLICOS" match alike. Only the opening text of each item is available, so a match
# further down the act is missed.
DOU_SELECTION_PATTERN = re.compile(
    r"concursos? publicos?|process[oa]s? seletiv[oa]s?|selec(ao|oes) public[ao]s?|selec(ao|oes) simplificad[ao]s?"
)
DOU_ACADEMIC_POSITION_PATTERN = re.compile(r"professor(a|es|as)?\b|docentes?\b|magisterio|pesquisador(a|es|as)?\b")
# Section 3 also looks for technical and engineering positions. A bare "tecnico" is avoided, since
# it also appears in bids ("qualificacao tecnica") and in admissions to technical courses; only
# the technician career names are kept.
DOU_SECTION_3_POSITION_PATTERN = re.compile(
    DOU_ACADEMIC_POSITION_PATTERN.pattern
    + r"|tecnologistas?\b|engenheir[oa]s?\b|analistas? em ciencia e tecnologia"
    + r"|tecnicos?[- ]administrativ|tecnic[oa]s? de laboratorio|tecnic[oa]s? em (ciencia|tecnologia|assuntos educacionais)"
    # Technicians of the technological development career, as in ITA's "Edital n 4/ITA/2025".
    + r"|tecnic[oa]s? da carreira de desenvolvimento tecnologico"
)
# Section 1: an act that authorizes a concurso or the filling of positions ("Autoriza a realizacao
# de concurso publico para o provimento de cargos...").
DOU_AUTHORIZATION_PATTERN = re.compile(
    r"autoriz\w*\b[^.;]{0,60}\b(concursos? publicos?|provimento d[eo]s? (\d[\d.]* )?(cargos|vagas))"
)
# Section 1: an act that creates, distributes or redistributes positions or vacancies. Commission
# posts and bonuses ("cargos de direcao", "cargos em comissao") are not concurso positions.
DOU_POSITION_CREATION_PATTERN = re.compile(
    r"\b(cri\w*|distribu\w*|redistribu\w*|remaneja\w*|amplia\w*)\b[^.;]{0,80}\b(\d[\d.]* )?(cargos|vagas)\b"
    r"(?! de direcao| em comissao| comissionad)"
    r"|quantitativo de (cargos|vagas)|banco de professor-equivalente|quadro de referencia dos servidores"
)
# Section 1: an act that only appoints, or authorizes appointing, those approved in a concurso
# already held, or extends its validity. Such an act is dropped unless it also authorizes a new
# concurso.
DOU_APPOINTMENT_ONLY_PATTERN = re.compile(
    r"autoriz\w* (a )?nomeac|nomeac\w* d[eo]s? candidatos aprovados|prorrog\w* (o )?prazo de validade"
)
DOU_NEW_CONCURSO_PATTERN = re.compile(r"realizacao de concursos?")
FIEC_VACANCY_API_URL = "https://fiec.selecty.com.br/backend/vacancy"
FIEC_VACANCY_PAGE_URL = "https://fiec.selecty.com.br/vaga/{vacancy_id}"
FIEC_VACANCIES_PER_PAGE = 50
FIEC_MAX_PAGES = 20
FIEC_HOME_URL = "https://fiec.selecty.com.br/"
FIEC_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "pt-BR,pt;q=0.9,en;q=0.8",
    "Accept-Encoding": "gzip, deflate, br",
    "Content-Type": "application/json",
    "Origin": "https://fiec.selecty.com.br",
    "Referer": "https://fiec.selecty.com.br/",
    "Sec-Fetch-Dest": "empty",
    "Sec-Fetch-Mode": "cors",
    "Sec-Fetch-Site": "same-origin",
}
INHIRE_API_URL = "https://api.inhire.app/job-posts/public/pages"
ATLANTICO_INHIRE_TENANT = "atlantico"
# The careers page also accepts a name slug after the job id, but the slug follows the job's
# title, which can be edited: the id alone keeps the link, the database key, stable.
ATLANTICO_JOB_PAGE_URL = "https://atlantico.inhire.app/vagas/{job_id}"
INHIRE_WORKPLACE_TYPES = {"Remote": "Remoto", "Hybrid": "Híbrido", "OnSite": "Presencial", "On-site": "Presencial"}
FUNCAP_EDITAIS_URL = "https://montenegro.funcap.ce.gov.br/sugba/script/con_edt_externo7.php?cnpj=00078007000126"
# The FUNCAP list goes back to 2011: only documents published in the last year are kept.
FUNCAP_DAYS_TO_KEEP = 365
# PROFIX-CE (Programa de Apoio à Fixação de Doutores no Ceará) documents are kept whatever their age.
FUNCAP_PROFIX_PATTERN = re.compile(r"profix|fixacao de doutores")
INSIGHTLAB_VACANCIES_URL = "https://www.insightlab.ufc.br/vagas/"
INSIGHTLAB_OPEN_PANEL_ID = "vagas-abertas"
# Fields of a position page, each an <h6> label followed by its <p> value, kept in the summary.
INSIGHTLAB_SUMMARY_FIELDS = (
    "Função",
    "Regime de contratação",
    "Carga Horária",
    "Você será responsável por",
    "Procuramos por pessoas",
    "Requisitos",
)
GREAT_VACANCIES_URL = "https://www.great.ufc.br/vagas/"
GREAT_OPEN_TAB_TITLE = "Vagas Abertas"
GREAT_NO_VACANCY_PATTERN = re.compile(r"n[ãa]o h[áa] vagas", re.IGNORECASE)
CEV_HOME_URL = "https://www.cev.uece.br/"
CEV_FEED_URL = "https://www.cev.uece.br/feed/"
# WordPress categories of the UECE/FUNECE professor selections ("professor-temporario" is FUNECE's
# temporary professor selection). "professor-indigena" holds SEDUC selections and is left out.
CEV_PROFESSOR_CATEGORY_FEED_URLS = [
    "https://www.cev.uece.br/category/professor-efetivo/feed/",
    "https://www.cev.uece.br/category/professor-substituto/feed/",
    "https://www.cev.uece.br/category/professor-visitante/feed/",
    "https://www.cev.uece.br/category/professor-temporario/feed/",
]
# Run on the normalized title (see normalize_for_matching) of main-feed posts and home-page concursos.
CEV_POSITION_PATTERN = re.compile(
    r"(professor(es)?|prof\.) (efetivo|adjunto|assistente|substituto|visitante|temporario)|pesquisador(a|es|as)?\b"
)
CEV_OTHER_EMPLOYER_PATTERN = re.compile(
    r"seduc|prefeitura|municip|indigena|funceme|pmce|cbmce|pcce|seas|itapipoca|taua|caninde"
)
CTI_EDITAIS_PAGES = {
    "CTI - PCI": "https://www.gov.br/cti/pt-br/programas-de-bolsas/pci/editais",
    "CTI - Editais": "https://www.gov.br/cti/pt-br/assuntos/editais",
}

# The *.ufc.br servers send the wrong intermediate certificate, so their chain cannot be
# verified with a standard CA bundle. Browsers download the right one from the URL in the
# certificate's "Authority Information Access" field; we do the same and append it to
# certifi's bundle instead of disabling verification.
UFC_INTERMEDIATE_CERT_URL = "http://secure.globalsign.com/cacert/rnpicpedugr46ovtlsca2025.crt"

REQUEST_TIMEOUT_SECONDS = 30
USER_AGENT = "Mozilla/5.0 (X11; Linux x86_64) web-scrap/0.1"


@dataclass
class Notice:
    source: str
    title: str
    link: str
    published: str  # ISO 8601 date, or "" when unknown
    summary: str


def build_ca_bundle_with_ufc_intermediate() -> str:
    """Return the path of a CA bundle made of certifi's roots plus the UFC intermediate."""
    response = requests.get(UFC_INTERMEDIATE_CERT_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    intermediate_cert_pem = ssl.DER_cert_to_PEM_cert(response.content)

    with open(certifi.where(), encoding="ascii") as certifi_bundle:
        root_certs_pem = certifi_bundle.read()

    ca_bundle_file = tempfile.NamedTemporaryFile("w", suffix=".pem", delete=False)
    with ca_bundle_file:
        ca_bundle_file.write(root_certs_pem + "\n" + intermediate_cert_pem)
    return ca_bundle_file.name


def create_session() -> requests.Session:
    session = requests.Session()
    session.headers["User-Agent"] = USER_AGENT
    session.verify = build_ca_bundle_with_ufc_intermediate()
    return session


def html_to_text(html: str) -> str:
    text = BeautifulSoup(html, "html.parser").get_text(" ")
    return " ".join(text.split())


def fetch_rss_notices(session: requests.Session, feed_url: str, source: str) -> list[Notice]:
    response = session.get(feed_url, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    channel = ElementTree.fromstring(response.content).find("channel")

    notices = []
    for item in channel.iter("item"):
        publication_date = item.findtext("pubDate", "")
        notices.append(
            Notice(
                source=source,
                title=html_to_text(item.findtext("title", "")),
                link=item.findtext("link", "").strip(),
                published=parsedate_to_datetime(publication_date).date().isoformat() if publication_date else "",
                summary=html_to_text(item.findtext("description", "")),
            )
        )
    return notices


def collect_progep(session: requests.Session) -> list[Notice]:
    """Follow every PROGEP category listed on the editais page and read its feed."""
    response = session.get(PROGEP_EDITAIS_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")

    notices = []
    for category_link in page.select("main article ul li a[href*='/category/']"):
        category_url = category_link["href"]
        if urlparse(category_url).hostname != "progep.ufc.br":
            continue
        category_name = category_link.get_text(strip=True)
        feed_url = category_url.rstrip("/") + "/feed/"
        notices += fetch_rss_notices(session, feed_url, source=f"PROGEP - {category_name}")
    return notices


def collect_prograd(session: requests.Session) -> list[Notice]:
    return fetch_rss_notices(session, PROGRAD_EDITAIS_FEED_URL, source="PROGRAD")


def collect_prppg(session: requests.Session) -> list[Notice]:
    """Read the PRPPG editais table: one row per edital with its title, status and result link."""
    response = session.get(PRPPG_EDITAIS_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")

    notices = []
    for table_row in page.select("main article table tbody tr"):
        cells = table_row.find_all("td")
        title_link = cells[0].find("a") if cells else None
        if title_link is None:
            continue
        status = cells[1].get_text(strip=True) if len(cells) > 1 else ""
        result_links = ", ".join(
            f"{result_link.get_text(strip=True)}: {result_link['href']}"
            for result_link in (cells[2].select("a[href]") if len(cells) > 2 else [])
        )
        notices.append(
            Notice(
                source="PRPPG",
                title=title_link.get_text(" ", strip=True),
                link=title_link["href"],
                published="",
                summary=" | ".join(part for part in (status, result_links) if part),
            )
        )
    return notices


def collect_deti(session: requests.Session) -> list[Notice]:
    return fetch_rss_notices(session, DETI_NEWS_FEED_URL, source="DETI")


def collect_ppgeti(session: requests.Session) -> list[Notice]:
    return fetch_rss_notices(session, PPGETI_NEWS_FEED_URL, source="PPGETI")


def collect_faifce(session: requests.Session) -> list[Notice]:
    return fetch_rss_notices(session, FAIFCE_EDITAIS_FEED_URL, source="FAIFCE")


def collect_gtel(session: requests.Session) -> list[Notice]:
    """Read the GTEL open-calls page: one notice per linked call, or the page text when there is none."""
    response = session.get(GTEL_OPEN_CALLS_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    page_content = page.select_one("#page-content .hentry")
    if page_content is None:
        raise ValueError(f"page content not found in {GTEL_OPEN_CALLS_URL}")

    notices = [
        Notice(source="GTEL", title=call_link.get_text(" ", strip=True), link=call_link["href"], published="", summary="")
        for call_link in page_content.select("a[href]")
        if call_link.get_text(strip=True)
    ]
    page_text = html_to_text(str(page_content))
    if not notices and page_text:
        notices.append(Notice(source="GTEL", title=page_text, link=GTEL_OPEN_CALLS_URL, published="", summary=""))
    return notices


def collect_lesc(session: requests.Session) -> list[Notice]:
    return fetch_rss_notices(session, LESC_FEED_URL, source="LESC")


def collect_fcpc(session: requests.Session) -> list[Notice]:
    response = session.get(
        FCPC_API_URL, params={"remove_pagination": "true"}, timeout=REQUEST_TIMEOUT_SECONDS
    )
    response.raise_for_status()

    notices = []
    for selective_process in response.json():
        situations = ", ".join(
            situation["name"] for situation in selective_process.get("selective_process_situation", [])
        )
        registrations_start = (selective_process.get("registrations_start") or {}).get("br", "?")
        registrations_end = (selective_process.get("registrations_end") or {}).get("br", "?")
        notices.append(
            Notice(
                source="FCPC",
                title=selective_process["name"],
                link=FCPC_PROCESS_PAGE_URL.format(process_id=selective_process["id"]),
                published=(selective_process.get("created_at") or {}).get("us", "")[:10],
                summary=(
                    f"{selective_process.get('type', '')} | {situations} | "
                    f"Inscrições: {registrations_start} a {registrations_end} | "
                    f"Vagas: {selective_process.get('number_of_vacancies', '?')}"
                ),
            )
        )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_unilab(session: requests.Session) -> list[Notice]:
    """Read the UNILAB professor editais and open each edital page for its date and study sectors.

    Only the edital lists above the page's first separator are read; below it there are links to
    older per-institute pages and to fixed documents (resolutions, forms), which are not notices.
    Study sectors on the Bahia campus are left out, and so are editais with none in Ceará.
    """
    response = session.get(UNILAB_PROFESSOR_EDITAIS_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    page_content = page.select_one("article .conteudo-pagina")
    if page_content is None:
        raise ValueError(f"page content not found in {UNILAB_PROFESSOR_EDITAIS_URL}")

    notices = []
    for element in page_content.find_all(recursive=False):
        if element.name == "hr":
            break
        if element.name != "ul":
            continue
        for list_item in element.find_all("li"):
            edital_link = list_item.find("a", href=True)
            if edital_link is None:
                continue
            edital_url = edital_link["href"]
            edital_response = session.get(edital_url, timeout=REQUEST_TIMEOUT_SECONDS)
            edital_response.raise_for_status()
            edital_page = BeautifulSoup(edital_response.text, "html.parser")
            date_published_meta = edital_page.select_one("article meta[itemprop='datePublished']")
            sector_sections = edital_page.select("article details")
            study_sectors = [
                sector_section.summary.get_text(" ", strip=True)
                for sector_section in sector_sections
                if sector_section.summary is not None
                and not UNILAB_BAHIA_CAMPUS_PATTERN.search(sector_section.get_text(" "))
            ]
            # Editais whose sectors are not in collapsible sections (e.g. 37/2025) are judged by the whole page.
            edital_text = edital_page.select_one("article").get_text(" ") if edital_page.select_one("article") else ""
            is_only_in_bahia = (
                not study_sectors
                if sector_sections
                else bool(UNILAB_BAHIA_CAMPUS_PATTERN.search(edital_text)) and "Ceará" not in edital_text
            )
            if is_only_in_bahia:
                continue
            notices.append(
                Notice(
                    source="UNILAB",
                    title=list_item.get_text(" ", strip=True),
                    link=edital_url,
                    published=date_published_meta["content"][:10] if date_published_meta else "",
                    summary=" | ".join(study_sectors),
                )
            )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_ifce(session: requests.Session) -> list[Notice]:
    """Read every result page of the IFCE selections search, following its "next page" link."""
    notices = []
    page_url = IFCE_SELECTIONS_URL
    while page_url:
        response = session.get(page_url, timeout=REQUEST_TIMEOUT_SECONDS)
        response.raise_for_status()
        page = BeautifulSoup(response.text, "html.parser")
        for selection_card in page.select(".processos-seletivos .card-ps"):
            card_header = selection_card.select_one("a.card-ps-header")
            if card_header is None:
                continue
            category = card_header.select_one(".hat")
            title = card_header.select_one(".title")
            status = card_header.select_one(".status")
            for icon in card_header.select(".material-symbols-rounded"):
                icon.decompose()  # icon names, e.g. "article", are written as text
            details = [
                f"{term.get_text(' ', strip=True)} {term.find_next_sibling('dd').get_text(' ', strip=True)}"
                for term in card_header.select("dl dt")
                if term.find_next_sibling("dd") is not None
            ]
            summary_parts = [element.get_text(" ", strip=True) for element in (category, status) if element] + details
            notices.append(
                Notice(
                    source="IFCE",
                    title=title.get_text(" ", strip=True) if title else card_header.get_text(" ", strip=True),
                    link=urljoin(page_url, card_header["href"]),
                    published="",
                    summary=" | ".join(summary_parts),
                )
            )
        next_page_link = page.select_one(".pagination a[href*='page=']:-soup-contains('Próxima')")
        page_url = urljoin(page_url, next_page_link["href"]) if next_page_link else None
    return notices


def fetch_ufca_child_pages(session: requests.Session, parent_page_id: int) -> list[dict]:
    response = session.get(
        UFCA_PAGES_API_URL,
        params={"parent": parent_page_id, "per_page": 100, "_fields": "id,link,title,date,modified"},
        timeout=REQUEST_TIMEOUT_SECONDS,
    )
    response.raise_for_status()
    return response.json()


def collect_ufca(session: requests.Session) -> list[Notice]:
    """Read the current UFCA professor editais: Docentes > <kind of position> > Editais Vigentes > <edital>.

    Finished editais ("Editais Finalizados") are left out.
    """
    notices = []
    for position_kind_page in fetch_ufca_child_pages(session, UFCA_PROFESSOR_PAGE_ID):
        position_kind = html_to_text(position_kind_page["title"]["rendered"])
        for group_page in fetch_ufca_child_pages(session, position_kind_page["id"]):
            if html_to_text(group_page["title"]["rendered"]) != UFCA_CURRENT_EDITAIS_TITLE:
                continue
            for edital_page in fetch_ufca_child_pages(session, group_page["id"]):
                notices.append(
                    Notice(
                        source="UFCA",
                        title=f"{html_to_text(edital_page['title']['rendered'])} - Docente {position_kind}",
                        link=edital_page["link"],
                        published=edital_page["date"][:10],
                        summary=f"Docente {position_kind} | Atualizado em {edital_page['modified'][:10]}",
                    )
                )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_inpe(session: requests.Session) -> list[Notice]:
    """Read the first page of INPE's open opportunities (scholarships, CLT selections, internships).

    The list is sorted newest first, 20 items per page; the first page spans about two months,
    which is enough for a weekly run. Each item shows its publication date as DD/MM/YYYY.
    """
    response = session.get(INPE_OPPORTUNITIES_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")

    notices = []
    for item in page.select("#content-core article.tileItem"):
        title_link = item.select_one("h2.tileHeadline a[href]")
        if title_link is None:
            continue
        published = ""
        for byline_part in item.select(".summary-view-icon"):
            if byline_part.select_one(".icon-day"):
                published_text = byline_part.get_text(strip=True)
                published = datetime.strptime(published_text, "%d/%m/%Y").date().isoformat()
        description = item.select_one(".tileDescription")
        notices.append(
            Notice(
                source="INPE",
                title=title_link.get_text(" ", strip=True),
                link=title_link["href"],
                published=published,
                summary=description.get_text(" ", strip=True) if description else "",
            )
        )
    return notices


def collect_lna(session: requests.Session) -> list[Notice]:
    """Read the LNA opportunities table and open the page of each call modified in the last year.

    Each table row has a title, a type ("Página" or "Link") and a modification date. "Link" rows
    only redirect to another row and are skipped, as are the old "Oportunidades" page, director
    selections and IC scholarships.
    """
    response = session.get(LNA_OPPORTUNITIES_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    table = page.select_one("table.listing")
    if table is None:
        raise ValueError(f"No opportunities table (table.listing) found on {LNA_OPPORTUNITIES_URL}")

    oldest_date_to_keep = (date.today() - timedelta(days=LNA_DAYS_TO_KEEP)).isoformat()
    notices = []
    for row in table.select("tbody tr"):
        cells = row.find_all("td")
        item_link = row.find("a", href=True)
        if len(cells) < 3 or item_link is None:
            continue
        item_url = urljoin(LNA_OPPORTUNITIES_URL, item_link["href"]).rstrip("/")
        item_type = cells[1].get_text(" ", strip=True)
        modified = parse_brazilian_date(cells[2].get_text(" ", strip=True))
        if (
            item_type != "Página"
            or item_url == LNA_OLD_OPPORTUNITIES_URL
            or modified < oldest_date_to_keep
            or LNA_SKIPPED_TITLE_PATTERN.search(normalize_for_matching(item_link.get_text(" ", strip=True)))
        ):
            continue
        notices.append(read_lna_call(session, item_url, modified))
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def read_lna_call(session: requests.Session, call_url: str, modified: str) -> Notice:
    """Read one LNA call page: its full title, publication date, registration period, profiles and editais."""
    response = session.get(call_url, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    content = page.select_one("#content-core")
    if content is None:
        raise ValueError(f"No call text (#content-core) found on {call_url}")
    content_text = content.get_text(" ", strip=True)

    # The registration period comes first: the task that reads the database uses it to tell
    # whether the call is still open. A call without one starts with its opening text instead.
    registration_match = LNA_REGISTRATION_PATTERN.search(content_text)
    summary_parts = [
        f"Inscrições: {registration_match.group(1)} a {registration_match.group(2)}"
        if registration_match
        else content_text[:300]
    ]
    profiles_heading = content.find(["h2", "h3"], string=re.compile(r"^\s*Perfis\s*$"))
    if profiles_heading is not None:
        profiles = []
        for element in profiles_heading.find_all_next(["h2", "li"]):
            if element.name == "h2":
                break
            profiles.append(element.get_text(" ", strip=True))
        if profiles:
            summary_parts.append(f"Perfis: {'; '.join(profiles)}")
    for document_link in content.find_all("a", href=re.compile(r"\.pdf$", re.IGNORECASE)):
        if "edital" in normalize_for_matching(document_link.get_text(" ", strip=True)):
            summary_parts.append(f"Edital: {urljoin(call_url, document_link['href'])}")

    title = page.select_one("h1.documentFirstHeading")
    published_date = page.select_one(".documentPublished")
    return Notice(
        source="LNA",
        title=title.get_text(" ", strip=True) if title else call_url,
        link=call_url,
        # Plone pages show "Publicado em DD/MM/YYYY"; a page without it falls back to the list's
        # modification date, the only other date available.
        published=(parse_brazilian_date(published_date.get_text(" ", strip=True)) if published_date else "") or modified,
        summary=" | ".join(summary_parts),
    )


def parse_brazilian_date(text: str) -> str:
    """Return the first DD/MM/YYYY or DD/MM/YY date in the text as ISO 8601, or "" when there is none."""
    date_match = re.search(r"\b(\d{2})/(\d{2})/(\d{4}|\d{2})\b", text)
    if date_match is None:
        return ""
    day, month, year = date_match.groups()
    if len(year) == 2:
        year = "20" + year
    try:
        return date(int(year), int(month), int(day)).isoformat()
    except ValueError:
        return ""


def collect_cti(session: requests.Session) -> list[Notice]:
    """Read CTI Renato Archer's PCI editais and general editais pages.

    Both pages list one document per list item (call, annex, result...), under a heading that
    names its process, such as "PROCESSO SELETIVO - EDITAL 03/2026". Year headings such as
    "==> 2026" only split the page and are skipped. An item's date, when it has one, is in its
    text, e.g. "Resultado Final - 02/12/26".
    """
    notices = []
    for source, page_url in CTI_EDITAIS_PAGES.items():
        response = session.get(page_url, timeout=REQUEST_TIMEOUT_SECONDS)
        response.raise_for_status()
        page = BeautifulSoup(response.text, "html.parser")
        for list_item in page.select("#page-document li"):
            document_link = list_item.find("a", href=True)
            if document_link is None:
                continue
            process_name = ""
            for heading in list_item.find_all_previous(["h2", "h3", "h4", "p"]):
                heading_text = heading.get_text(" ", strip=True)
                if heading_text and not heading_text.startswith("=") and heading.find_parent("li") is None:
                    process_name = heading_text.rstrip(":").strip()
                    break
            item_text = list_item.get_text(" ", strip=True)
            # Some items repeat their process name; prefixing it again would only double the title.
            is_process_in_item = process_name.upper() in item_text.upper() or item_text.upper() in process_name.upper()
            notices.append(
                Notice(
                    source=source,
                    title=item_text if not process_name or is_process_in_item else f"{process_name}: {item_text}",
                    link=urljoin(page_url, document_link["href"]),
                    published=parse_brazilian_date(item_text),
                    summary="",
                )
            )
    return notices


def collect_fiec(session: requests.Session) -> list[Notice]:
    """Read every open FIEC job opening from the Selecty portal's search API, page by page.

    The Selecty API answers 403 to requests that do not look like a real browser. To avoid that,
    the session first visits the FIEC home page (obtaining the session cookie the site's front end
    would have) and then sends the search POST with the full browser headers in FIEC_HEADERS.
    The API answers a POST with a JSON body {"page": N, "limit": M}; an empty page ends the list.
    """
    notices = []
    # Visit the home page first so the session gets the cookies a real browser would have.
    session.get(FIEC_HOME_URL, headers=FIEC_HEADERS, timeout=REQUEST_TIMEOUT_SECONDS)
    for page_number in range(1, FIEC_MAX_PAGES + 1):
        response = session.post(
            FIEC_VACANCY_API_URL,
            json={"page": page_number, "limit": FIEC_VACANCIES_PER_PAGE},
            headers=FIEC_HEADERS,
            timeout=REQUEST_TIMEOUT_SECONDS,
        )
        response.raise_for_status()
        vacancies = response.json().get("items", [])
        if not vacancies:
            break
        for vacancy in vacancies:
            location = ", ".join(part for part in (vacancy.get("city"), vacancy.get("state")) if part)
            deadline_year, _, deadline_rest = (vacancy.get("finished_date") or "")[:10].partition("-")
            deadline_month, _, deadline_day = deadline_rest.partition("-")
            deadline = f"{deadline_day}/{deadline_month}/{deadline_year}" if deadline_day else ""
            summary_parts = [
                vacancy.get("company_name") or "",
                location,
                f"Salário: {vacancy['salary']}" if vacancy.get("salary") else "",
                f"Inscrições até {deadline}" if deadline else "",
                html_to_text(vacancy.get("activities") or ""),
            ]
            notices.append(
                Notice(
                    source="FIEC",
                    title=vacancy["occupation"],
                    link=FIEC_VACANCY_PAGE_URL.format(vacancy_id=vacancy["id"]),
                    published=(vacancy.get("published_date") or "")[:10],
                    summary=" | ".join(part for part in summary_parts if part),
                )
            )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_atlantico(session: requests.Session) -> list[Notice]:
    """Read every published Instituto Atlântico job from the InHire public careers API.

    The job list only has each job's title and place, so each job's detail is also read for its
    description, publication date and contract type.
    """
    headers = {"X-Tenant": ATLANTICO_INHIRE_TENANT}
    response = session.get(INHIRE_API_URL, headers=headers, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    careers_page = response.json()
    if "jobsPage" not in careers_page:
        raise ValueError(f"No job list (jobsPage) in the InHire careers page of {ATLANTICO_INHIRE_TENANT!r}")

    notices = []
    for job in careers_page["jobsPage"]:
        if job.get("status") != "published":
            continue
        detail_response = session.get(
            f"{INHIRE_API_URL}/{job['jobId']}", headers=headers, timeout=REQUEST_TIMEOUT_SECONDS
        )
        detail_response.raise_for_status()
        job_detail = detail_response.json()
        workplace_type = job.get("workplaceType") or job_detail.get("workplaceType") or ""
        summary_parts = [
            INHIRE_WORKPLACE_TYPES.get(workplace_type, workplace_type),
            job.get("location") or "",
            ", ".join(job_detail.get("contractType") or []),
            html_to_text(job_detail.get("description") or "")[:500],
        ]
        notices.append(
            Notice(
                source="Atlântico",
                title=(job.get("displayName") or job_detail.get("displayName") or "").strip(),
                link=ATLANTICO_JOB_PAGE_URL.format(job_id=job["jobId"]),
                published=(job_detail.get("publishedAt") or "")[:10],
                summary=" | ".join(part for part in summary_parts if part),
            )
        )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_funcap(session: requests.Session) -> list[Notice]:
    """Read FUNCAP's editais page: one notice per document (edital, addendum, result...).

    Each edital is a table row with its name, followed by rows with its documents, each with a
    link to ../edital/<id>.pdf and a "Publicação: YYYY-MM-DD" date. The "Plataforma Montenegro"
    links under some documents lead to the application system, not to a document, and are skipped.
    """
    response = session.get(FUNCAP_EDITAIS_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.content, "html.parser")
    if page.select_one("td.c58") is None:
        raise ValueError(f"No edital name (td.c58) found on {FUNCAP_EDITAIS_URL}")

    oldest_date_to_keep = (date.today() - timedelta(days=FUNCAP_DAYS_TO_KEEP)).isoformat()
    notices = []
    for document_link in page.select('a[href*="/edital/"]'):
        edital_cell = document_link.find_previous("td", class_="c58")
        edital_name = edital_cell.get_text(" ", strip=True) if edital_cell else ""
        document_name = document_link.get_text(" ", strip=True)
        date_match = re.search(r"\d{4}-\d{2}-\d{2}", document_link.parent.get_text(" ", strip=True))
        published = date_match.group(0) if date_match else ""
        is_profix = bool(FUNCAP_PROFIX_PATTERN.search(normalize_for_matching(f"{edital_name} {document_name}")))
        if not is_profix and published < oldest_date_to_keep:
            continue
        # The edital's own document usually repeats the edital name; prefixing it would double it.
        is_edital_in_document = normalize_for_matching(edital_name) in normalize_for_matching(document_name)
        title = document_name if not edital_name or is_edital_in_document else f"{edital_name}: {document_name}"
        if is_profix and "PROFIX-CE" not in title.upper():
            title = f"{title} (PROFIX-CE)"
        notices.append(
            Notice(
                source="FUNCAP",
                title=title,
                link=urljoin(FUNCAP_EDITAIS_URL, document_link["href"]),
                published=published,
                summary=edital_name,
            )
        )
    notices.sort(key=lambda notice: notice.published, reverse=True)
    return notices


def collect_insightlab(session: requests.Session) -> list[Notice]:
    """Read the open positions of Insight Lab's "Vagas Abertas" tab and open each position's page.

    The tab is a grid of links to https://www.insightlab.ufc.br/vaga/<slug>/; an empty grid means
    that there is no open position.
    """
    response = session.get(INSIGHTLAB_VACANCIES_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    open_panel = page.find(id=INSIGHTLAB_OPEN_PANEL_ID)
    if open_panel is None:
        raise ValueError(f"No open positions tab (#{INSIGHTLAB_OPEN_PANEL_ID}) found on {INSIGHTLAB_VACANCIES_URL}")

    vacancy_urls = []
    for vacancy_link in open_panel.select('a[href*="/vaga/"]'):
        vacancy_url = urljoin(INSIGHTLAB_VACANCIES_URL, vacancy_link["href"])
        if vacancy_url not in vacancy_urls:
            vacancy_urls.append(vacancy_url)
    return [read_insightlab_vacancy(session, vacancy_url) for vacancy_url in vacancy_urls]


def read_insightlab_vacancy(session: requests.Session, vacancy_url: str) -> Notice:
    """Read one Insight Lab position page: its title, publication date, fields, deadline and edital."""
    response = session.get(vacancy_url, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    content = page.select_one(".mkdf-content .mkdf-container-inner")
    if content is None:
        raise ValueError(f"No position text (.mkdf-content .mkdf-container-inner) found on {vacancy_url}")

    fields = {}
    for label in content.find_all("h6"):
        value = label.find_next_sibling("p")
        if value is not None:
            fields[label.get_text(" ", strip=True).rstrip(":")] = value.get_text("\n", strip=True)
    summary_parts = [
        f"{name}: {fields[name].replace(chr(10), ' ')[:300]}" for name in INSIGHTLAB_SUMMARY_FIELDS if fields.get(name)
    ]
    # The deadline is the first dated step of "Etapas de seleção", e.g. "Envio de currículos: 27/10/2026 a
    # 29/10/2026"; a notice of changed dates may come before it.
    dated_steps = [
        step for step in fields.get("Etapas de seleção", "").splitlines() if re.search(r"\d{2}/\d{2}/\d{2,4}", step)
    ]
    if dated_steps:
        summary_parts.append(f"Prazo: {dated_steps[0].lstrip('● ').rstrip(';')}")
    edital_link = content.find("a", href=re.compile(r"\.pdf$", re.IGNORECASE))
    if edital_link is not None:
        summary_parts.append(f"Edital: {urljoin(vacancy_url, edital_link['href'])}")

    title = content.find(["h1", "h2", "h3", "h4"])
    date_match = re.search(r'"datePublished":"(\d{4}-\d{2}-\d{2})', response.text)
    return Notice(
        source="Insight Lab",
        title=title.get_text(" ", strip=True) if title else fields.get("Função", vacancy_url),
        link=vacancy_url,
        published=date_match.group(1) if date_match else "",
        summary=" | ".join(summary_parts),
    )


def collect_great(session: requests.Session) -> list[Notice]:
    """Read the open positions of GREat's "Vagas Abertas" tab.

    The page has Elementor tabs for open positions, closed positions and the CV bank; only the
    first one is read. Each position is a heading followed by buttons (edital, result, how to
    apply...). With no open position, the tab only has a "Não há vagas abertas no momento" heading.
    """
    response = session.get(GREAT_VACANCIES_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    open_tab = next(
        (tab for tab in page.select('[role="tab"]') if tab.get_text(" ", strip=True) == GREAT_OPEN_TAB_TITLE), None
    )
    open_panel = page.find(id=open_tab.get("aria-controls")) if open_tab is not None else None
    if open_panel is None:
        raise ValueError(f"No {GREAT_OPEN_TAB_TITLE!r} tab found on {GREAT_VACANCIES_URL}")
    return read_great_panel(open_panel)


def read_great_panel(panel: Tag) -> list[Notice]:
    """Return one notice per position heading of a GREat tab, with the links of its buttons."""
    positions = []  # [title, [(button text, button link), ...]]
    for widget in panel.select(".elementor-widget"):
        heading = widget.select_one(".elementor-heading-title")
        if heading is not None:
            heading_text = heading.get_text(" ", strip=True)
            if heading_text and not GREAT_NO_VACANCY_PATTERN.search(heading_text):
                positions.append([" ".join(heading_text.split()), []])
            continue
        if positions:
            for button in widget.find_all("a", href=True):
                positions[-1][1].append((button.get_text(" ", strip=True), urljoin(GREAT_VACANCIES_URL, button["href"])))
            if not widget.find("a", href=True) and "elementor-widget-button" in widget.get("class", []):
                positions[-1][1].append((widget.get_text(" ", strip=True), ""))

    notices = []
    for title, buttons in positions:
        # A position has no page of its own: its first linked document (usually the edital) is its link.
        linked_buttons = [(text, link) for text, link in buttons if link]
        notices.append(
            Notice(
                source="GREat",
                title=title,
                link=linked_buttons[0][1] if linked_buttons else f"{GREAT_VACANCIES_URL}#{quote(title)}",
                published="",
                summary=" | ".join(f"{text}: {link}" if link else text for text, link in buttons),
            )
        )
    return notices


def is_uece_position(title: str) -> bool:
    """Tell whether a CEV title is about a UECE/FUNECE professor or researcher selection."""
    normalized_title = normalize_for_matching(title)
    return bool(CEV_POSITION_PATTERN.search(normalized_title)) and not CEV_OTHER_EMPLOYER_PATTERN.search(
        normalized_title
    )


def collect_uece(session: requests.Session) -> list[Notice]:
    """Read the UECE/FUNECE professor and researcher selections run by the CEV.

    Three sources are merged, without repeating a link: every post of the CEV's professor
    categories, the posts of its main feed (10 items) whose title names such a selection, and the
    concursos of the home page list ("Concurso Professor Adjunto da Funece 2025") that do.
    """
    notices = []
    for category_feed_url in CEV_PROFESSOR_CATEGORY_FEED_URLS:
        notices.extend(fetch_rss_notices(session, category_feed_url, source="UECE"))
    notices.extend(
        notice for notice in fetch_rss_notices(session, CEV_FEED_URL, source="UECE") if is_uece_position(notice.title)
    )

    response = session.get(CEV_HOME_URL, timeout=REQUEST_TIMEOUT_SECONDS)
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    concurso_links = page.select(".ListagemProjetos ul.ListaEst a[href]")
    if not concurso_links:
        raise ValueError(f"No concurso list (.ListagemProjetos ul.ListaEst) found on {CEV_HOME_URL}")
    for concurso_link in concurso_links:
        concurso_title = concurso_link.get_text(" ", strip=True)
        if is_uece_position(concurso_title):
            notices.append(
                Notice(
                    source="UECE",
                    title=concurso_title,
                    link=urljoin(CEV_HOME_URL, concurso_link["href"]),
                    published="",
                    summary="Página do concurso na CEV/UECE",
                )
            )

    unique_notices = {}
    for notice in notices:
        unique_notices.setdefault(notice.link, notice)
    return sorted(unique_notices.values(), key=lambda notice: notice.published, reverse=True)


def normalize_for_matching(text: str) -> str:
    """Lower-case the text and strip its accents, e.g. "Concurso PÚBLICO" -> "concurso publico"."""
    return unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode("ascii").lower()


def is_relevant_dou_item(item: dict, section_code: str) -> bool:
    """Tell whether a DOU item should be kept.

    Section 1 anticipates concursos before their edital: it keeps acts that authorize a concurso
    or the filling of positions, acts that create, distribute or redistribute positions or
    vacancies, and any act naming a selection for a professor or researcher position. Acts that
    only appoint those approved in a concurso already held are dropped, unless they name a
    professor or researcher selection.

    Section 3 finds editais already published: it keeps editais (not notifications) naming a
    concurso or selection for a professor, researcher, tecnologista, engineer, technician or
    science-and-technology analyst position.
    """
    matching_text = normalize_for_matching(" ".join((item["title"], item["content"], item["hierarchyStr"])))
    has_selection = DOU_SELECTION_PATTERN.search(matching_text) is not None
    if section_code == "do3":
        is_edital = item["artType"].startswith("Edital") and item["artType"] != "Edital de Notificação"
        return is_edital and has_selection and DOU_SECTION_3_POSITION_PATTERN.search(matching_text) is not None

    if has_selection and DOU_ACADEMIC_POSITION_PATTERN.search(matching_text):
        return True
    is_authorization_or_creation = bool(
        DOU_AUTHORIZATION_PATTERN.search(matching_text) or DOU_POSITION_CREATION_PATTERN.search(matching_text)
    )
    is_appointment_only = bool(
        DOU_APPOINTMENT_ONLY_PATTERN.search(matching_text) and not DOU_NEW_CONCURSO_PATTERN.search(matching_text)
    )
    return is_authorization_or_creation and not is_appointment_only


def collect_dou(session: requests.Session) -> list[Notice]:
    """Read the Diário Oficial da União sections 1 and 3 of the last days and keep the relevant acts.

    See is_relevant_dou_item for what each section keeps. The reading page embeds the day's items
    as JSON in a <script id="params"> tag; a day without an edition (weekends, holidays) has no items.
    """
    notices = []
    for section_code, source in DOU_SECTIONS.items():
        for days_ago in range(DOU_DAYS_TO_READ):
            edition_date = date.today() - timedelta(days=days_ago)
            notices += read_dou_section_day(session, section_code, source, edition_date)
    return notices


def fetch_dou_section_items(session: requests.Session, section_code: str, edition_date: date) -> list[dict]:
    """Return every item of one day of one DOU section, as the reading page embeds them."""
    response = session.get(
        DOU_SECTION_URL.format(section=section_code, date=edition_date.strftime("%d-%m-%Y")),
        timeout=REQUEST_TIMEOUT_SECONDS,
    )
    response.raise_for_status()
    page = BeautifulSoup(response.text, "html.parser")
    params_script = page.find("script", id="params")
    if params_script is None:
        raise ValueError(f"DOU {section_code} page of {edition_date} has no embedded items")
    return json.loads(params_script.string).get("jsonArray", [])


def read_dou_section_day(session: requests.Session, section_code: str, source: str, edition_date: date) -> list[Notice]:
    """Read one day of one DOU section and return its relevant acts as notices."""
    notices = []
    for item in fetch_dou_section_items(session, section_code, edition_date):
        if not is_relevant_dou_item(item, section_code):
            continue
        hierarchy = item["hierarchyList"]
        institution_name = hierarchy[1] if len(hierarchy) > 1 else item["hierarchyStr"]
        notices.append(
            Notice(
                source=source,
                title=f"{institution_name}: {item['title']}",
                link=DOU_ARTICLE_URL.format(url_title=item["urlTitle"]),
                published=parse_brazilian_date(item["pubDate"]),
                summary=item["content"],
            )
        )
    return notices


def is_from_year(notice: Notice, year: int) -> bool:
    """Tell whether a notice belongs to the given year.

    Dated notices are compared by their publication date. Undated ones (PRPPG, GTEL) are
    kept when the year appears in their title, link or summary, e.g. in the
    ".../wp-content/uploads/2026/05/edital.pdf" path of the edital file.
    """
    if notice.published:
        return notice.published.startswith(str(year))
    return str(year) in f"{notice.title} {notice.link} {notice.summary}"


COLLECTORS = {
    "progep": collect_progep,
    "prograd": collect_prograd,
    "prppg": collect_prppg,
    "deti": collect_deti,
    "ppgeti": collect_ppgeti,
    "lesc": collect_lesc,
    "gtel": collect_gtel,
    "fcpc": collect_fcpc,
    "unilab": collect_unilab,
    "ifce": collect_ifce,
    "faifce": collect_faifce,
    "ufca": collect_ufca,
    "inpe": collect_inpe,
    "lna": collect_lna,
    "cti": collect_cti,
    "fiec": collect_fiec,
    "atlantico": collect_atlantico,
    "funcap": collect_funcap,
    "insightlab": collect_insightlab,
    "great": collect_great,
    "uece": collect_uece,
    "dou": collect_dou,
}


DATABASE_SCHEMA_VERSION = 1
DATABASE_SCHEMA = """
CREATE TABLE IF NOT EXISTS notices (
    link          TEXT PRIMARY KEY,
    source        TEXT NOT NULL,
    title         TEXT NOT NULL,
    published     TEXT,             -- ISO 8601 date, NULL when unknown
    summary       TEXT NOT NULL,
    first_seen_at TEXT NOT NULL,    -- UTC timestamp of the run that first collected it
    last_seen_at  TEXT NOT NULL     -- UTC timestamp of the latest run that collected it
);
CREATE INDEX IF NOT EXISTS idx_notices_source_published ON notices (source, published);
"""


def open_database(database_path: str) -> sqlite3.Connection:
    """Open the notices database, creating its tables when they do not exist yet."""
    connection = sqlite3.connect(database_path)
    connection.row_factory = sqlite3.Row
    current_schema_version = connection.execute("PRAGMA user_version").fetchone()[0]
    if current_schema_version < DATABASE_SCHEMA_VERSION:
        connection.executescript(DATABASE_SCHEMA)
        connection.execute(f"PRAGMA user_version = {DATABASE_SCHEMA_VERSION}")
        connection.commit()
    return connection


def save_notices(connection: sqlite3.Connection, notices: list[Notice], run_timestamp: str) -> list[Notice]:
    """Insert new notices and update the ones already stored. Return the notices that were new."""
    known_links = {row["link"] for row in connection.execute("SELECT link FROM notices")}
    with connection:
        connection.executemany(
            """
            INSERT INTO notices (link, source, title, published, summary, first_seen_at, last_seen_at)
            VALUES (:link, :source, :title, :published, :summary, :run_timestamp, :run_timestamp)
            ON CONFLICT (link) DO UPDATE SET
                source = excluded.source,
                title = excluded.title,
                published = excluded.published,
                summary = excluded.summary,
                last_seen_at = excluded.last_seen_at
            """,
            [
                {
                    "link": notice.link,
                    "source": notice.source,
                    "title": notice.title,
                    "published": notice.published or None,
                    "summary": notice.summary,
                    "run_timestamp": run_timestamp,
                }
                for notice in notices
            ],
        )
    new_notices = []
    for notice in notices:
        if notice.link not in known_links:
            known_links.add(notice.link)
            new_notices.append(notice)
    return new_notices


def delete_old_notices(
    connection: sqlite3.Connection, retention_days: int, run_timestamp: str, failed_source_names: set[str]
) -> int:
    """Delete notices older than `retention_days` that the current run no longer found. Return how many.

    A notice's age comes from its publication date, or from when it was first seen when it has
    none. Notices still found on their site are kept even when old: deleting them would only
    make the next run insert them again as new. Notices of sources that failed this run are
    kept too, since the run could not see whether they are still on their site. A source name
    such as "progep" matches the stored labels "PROGEP" and "PROGEP - <category>"; the names in
    SOURCE_LABELS match their own label instead.
    """
    cutoff_date = (datetime.fromisoformat(run_timestamp).date() - timedelta(days=retention_days)).isoformat()
    failed_source_condition = ""
    query_parameters: dict[str, str] = {"cutoff_date": cutoff_date, "run_timestamp": run_timestamp}
    for index, source_name in enumerate(sorted(failed_source_names)):
        failed_source_condition += f" AND source != :failed_{index} AND source NOT LIKE :failed_{index} || ' - %'"
        query_parameters[f"failed_{index}"] = SOURCE_LABELS.get(source_name, source_name.upper())
    with connection:
        cursor = connection.execute(
            f"""
            DELETE FROM notices
            WHERE COALESCE(published, first_seen_at) < :cutoff_date
              AND last_seen_at < :run_timestamp{failed_source_condition}
            """,
            query_parameters,
        )
    return cursor.rowcount


def export_notices_to_json(connection: sqlite3.Connection, json_path: str) -> int:
    """Write every stored notice to a JSON file in a stable order, so git diffs show only real changes.

    `last_seen_at` is left out because it changes on every run.
    """
    rows = connection.execute(
        """
        SELECT source, title, link, published, summary, first_seen_at
        FROM notices
        ORDER BY source, published DESC, link
        """
    ).fetchall()
    with open(json_path, "w", encoding="utf-8") as json_file:
        json.dump([dict(row) for row in rows], json_file, ensure_ascii=False, indent=2)
        json_file.write("\n")
    return len(rows)


def print_notices(notices: list[Notice], max_summary_length: int = 200) -> None:
    current_source = None
    for notice in notices:
        if notice.source != current_source:
            current_source = notice.source
            print(f"\n=== {current_source} ===")
        summary = notice.summary
        if len(summary) > max_summary_length:
            summary = summary[:max_summary_length].rstrip() + "..."
        print(f"\n[{notice.published or '----------'}] {notice.title}\n  {notice.link}\n  {summary}")


def print_warning(message: str) -> None:
    """Print a warning; on GitHub Actions, as a workflow command so it shows as a yellow annotation."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        # Workflow command values must escape %, CR and LF.
        escaped_message = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::warning::{escaped_message}", file=sys.stderr)
    else:
        print(f"[warning] {message}", file=sys.stderr)


def is_site_outage(error: requests.RequestException) -> bool:
    """Tell whether a request error means the site is down: a timeout, a failed connection or a 5xx reply.

    A 4xx reply is not an outage: it usually means the page moved, which needs a fix here.
    """
    if isinstance(error, requests.HTTPError):
        return error.response is not None and error.response.status_code >= 500
    return isinstance(error, (requests.Timeout, requests.ConnectionError))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument(
        "--sources", nargs="+", choices=COLLECTORS, default=list(COLLECTORS), help="sites to collect (default: all)"
    )
    parser.add_argument(
        "--year", type=int, default=date.today().year, help="keep only notices from this year (default: current year)"
    )
    parser.add_argument("--all-years", action="store_true", help="keep notices from every year")
    parser.add_argument(
        "--database", metavar="PATH", default="notices.db", help="SQLite database to store notices in (default: %(default)s)"
    )
    parser.add_argument("--export-json", metavar="PATH", help="also export every stored notice to a JSON file")
    parser.add_argument(
        "--retention-days",
        type=int,
        default=60,
        help="delete stored notices older than this that are no longer on their site (default: %(default)s)",
    )
    arguments = parser.parse_args()

    session = create_session()
    collected_notices: list[Notice] = []
    has_failed_source = False
    failed_source_names: set[str] = set()
    for source_name in arguments.sources:
        try:
            collected_notices += COLLECTORS[source_name](session)
        except (requests.Timeout, requests.ConnectionError, requests.HTTPError) as error:
            failed_source_names.add(source_name)
            if source_name in SOURCES_WITH_IGNORED_OUTAGES and is_site_outage(error):
                print_warning(f"{source_name}: site down, skipped this run: {error}")
            else:
                print(f"[error] {source_name}: {error}", file=sys.stderr)
                has_failed_source = True
        except (requests.RequestException, ElementTree.ParseError, KeyError, ValueError) as error:
            print(f"[error] {source_name}: {error}", file=sys.stderr)
            has_failed_source = True
            failed_source_names.add(source_name)

    # Every collected notice is stored; the year filter only applies to what is printed.
    run_timestamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
    connection = open_database(arguments.database)
    new_notices = save_notices(connection, collected_notices, run_timestamp)
    deleted_count = delete_old_notices(connection, arguments.retention_days, run_timestamp, failed_source_names)

    if arguments.all_years:
        notices_to_print = collected_notices
    else:
        notices_to_print = [notice for notice in collected_notices if is_from_year(notice, arguments.year)]
    print_notices(notices_to_print)

    print(f"\n##### {len(new_notices)} new notice(s) since the last run #####")
    print_notices(new_notices)

    print(f"\nSaved {len(collected_notices)} notices to {arguments.database}")
    print(f"Deleted {deleted_count} notices older than {arguments.retention_days} days that are no longer on their site")
    if arguments.export_json:
        exported_count = export_notices_to_json(connection, arguments.export_json)
        print(f"Exported {exported_count} notices to {arguments.export_json}")
    connection.close()

    sys.exit(1 if has_failed_source else 0)


if __name__ == "__main__":
    main()
