#!/usr/bin/env python3
"""
build.py: the NMFlix catalogue feed. See docs/NMFLIX_ROWS_PLAN.md.

    python tools/flix_feed/build.py --out <dir>                # full build
    python tools/flix_feed/build.py --out <dir> --limit 150    # smoke run, first 150 titles
    python tools/flix_feed/build.py --out <dir> --cache <dir>  # keep per-title responses between runs

Writes three files into --out:

    catalog.json   every title the app can show, with its art already chosen
    rows.json      candidate rows the box ranks and personalises; it never discovers on its own
    report.json    what was built, what was missing, how big it is

The key comes from the TMDB_API_KEY environment variable (GitHub Actions) or from local.properties
(a local run). It is never printed and never written into the output.

Art rules (the plan, section "Art rules the feed enforces"):
  backdrop  the best textless backdrop (iso_639_1 null), 16:9 within tolerance, at least 1280 wide,
            ranked by vote average with a vote-count floor, ties to the wider upload
  logo      the top-voted English PNG logo, preferring wide wordmarks over tall crests
  poster    only a fallback for a title with no backdrop
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import os
import random
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from pathlib import Path

API = "https://api.themoviedb.org/3"
IMAGE = "https://image.tmdb.org/t/p/"
IMDB_RATINGS = "https://datasets.imdbws.com/title.ratings.tsv.gz"

# Image rungs the app draws. The card is w780 (CardBandW 334dp at 2x is 668px), the detail backdrop
# w1280 fills the frame, the logo w500, the poster fallback w342.
SIZE_CARD = "w780"
SIZE_BACKDROP = "w1280"
SIZE_LOGO = "w500"
SIZE_POSTER = "w342"

# Backdrop selection.
BACKDROP_MIN_W = 1280
BACKDROP_ASPECT = 16 / 9
BACKDROP_ASPECT_TOL = 0.04
BACKDROP_VOTE_FLOOR = 2          # under this many votes the average means nothing; fall back to width
LOGO_WIDE_RATIO = 4.0            # width / height at or above this is a wordmark; below it a crest
OVERVIEW_CHARS = 300             # the row detail shows three lines; the detail page fetches the rest live
KEYWORDS_MAX = 8
RECS_MAX = 12
CAST_MAX = 10          # billed cast with character names: the search index matches "beast boy" and "kevin hart"
DIRECTORS_MAX = 2
POPULAR_PAGES = {"movie": 500, "tv": 500}   # the name index: 20 a page, so 10,000 films and 10,000 series (the search plan, 2026-10-04)
# The second wave of the universe: titles the first wave recommends, most recommended first, up to this many.
RECOMMENDED_WAVE = 2500
# New releases, read apart from the 50-vote floor: a film two weeks out has a handful of votes, so the name index left it
# out and a customer's search could not find it (Drummer Boy, released 2026-11-05 with 7 votes, 2026-11-24).
RECENT_DAYS = 120
RECENT_MIN_VOTES = 3
RECENT_PAGES = 10                # 20 a page, a kind
ANIME_KEYWORD = "anime"
FOREIGN_VOTE_FLOOR = 5000
FOREIGN_RECENT_MOVIE_VOTES = 3500
FOREIGN_RECENT_YEAR = 2020
FOREIGN_TV_VOTE_FLOOR = 5000
FOREIGN_MIN_RATING = 7.2
FOREIGN_MIN_MOVIE_IMDB = 7.5
FOREIGN_MIN_TV_IMDB = 7.8
MAX_NON_EN_PER_ROW = 1
US_THEATRICAL_CERTS = {"G", "PG", "PG-13", "R", "NC-17"}
CHATTER_GENRES = {"Talk", "News", "Reality", "Soap"}
TV_NO_CHATTER = "10767,10763,10764,10766"
IMDB_VOTE_FLOOR = 1000
MOVIE_MIN_RUNTIME = 60           # a short film in a feature row reads as a mistake (Thriller, 1983, 13 minutes)

# Quality prior, the same numbers RowAssembler.qualityPrior uses on the box, so a score here and there agree.
PRIOR_WEIGHT = 300.0
GLOBAL_MEAN = 6.4

RATE_PER_S = 20                  # TMDB allows about 50/s; this leaves room for every box's live calls
WORKERS = 8
RETRIES = 4

THEATRICAL_WINDOW_DAYS = 30
NEW_WEEK_DAYS = 21
AIRING_WINDOW_DAYS = 14

DEFAULT_CONTROL_PATH = Path(__file__).resolve().parent / "control.json"


def load_control(path: Path | None) -> dict:
    """Editorial & fleet feed control config (zero D1 writes; shipped in rows.json)."""
    base = {
        "version": 1,
        "region": "US",
        "foreign_policy": {
            "crossover_movie_votes": FOREIGN_VOTE_FLOOR,
            "crossover_recent_movie_votes": FOREIGN_RECENT_MOVIE_VOTES,
            "crossover_recent_year": FOREIGN_RECENT_YEAR,
            "crossover_tv_votes": FOREIGN_TV_VOTE_FLOOR,
            "crossover_min_rating": FOREIGN_MIN_RATING,
            "crossover_min_movie_imdb": FOREIGN_MIN_MOVIE_IMDB,
            "crossover_min_tv_imdb": FOREIGN_MIN_TV_IMDB,
            "max_non_en_per_row": MAX_NON_EN_PER_ROW,
        },
        "rotation": {"enabled": True, "lead_pool": 18, "temperature": 2.2},
        "planner": {"max_non_en_per_row": MAX_NON_EN_PER_ROW, "affinity_lift": 1.35, "sample_pull": 2.4},
        "pinned_hero": None,
        "blocked_keys": [],
        "boosted_keys": {},
        "featured_rows": [],
    }
    src = path or (DEFAULT_CONTROL_PATH if DEFAULT_CONTROL_PATH.exists() else None)
    if src and src.exists():
        loaded = json.loads(src.read_text(encoding="utf-8"))
        for k, v in loaded.items():
            if isinstance(v, dict) and isinstance(base.get(k), dict):
                base[k] = {**base[k], **v}
            else:
                base[k] = v
    return base


# ------------------------------------------------------------------ the universe and the candidate rows
#
# Every row kind the planner may use, with the query that generates its members. `kind` is the archetype
# the box's RowAssembler already knows. Labels with {genre} are filled per genre. `pages` is how deep to
# read; two pages of twenty is enough for a row that shows ten.
def cohorts(today: date, region: str = "US") -> list[dict]:
    since_theatre = (today - timedelta(days=THEATRICAL_WINDOW_DAYS)).isoformat()
    since_week = (today - timedelta(days=NEW_WEEK_DAYS)).isoformat()
    since_airing = (today - timedelta(days=AIRING_WINDOW_DAYS)).isoformat()
    today_iso = today.isoformat()
    us_movie = {
        "region": region,
        "watch_region": region,
        "include_adult": "false",
        "language": "en-US",
        "with_original_language": "en",
    }
    us_tv = {
        "watch_region": region,
        "include_adult": "false",
        "language": "en-US",
        "with_original_language": "en",
        "without_genres": TV_NO_CHATTER,
    }
    rows: list[dict] = [
        # Anchors: US-tuned trending, theatrical, new releases, and airing US series
        {"id": "trending-day", "kind": "TRENDING", "label": "Trending Now", "path": "/trending/all/day", "pages": 3,
         "type": "mixed", "query": {"language": "en-US"}},
        {"id": "trending-week", "kind": "TRENDING", "label": "Trending This Week", "path": "/trending/all/week", "pages": 3,
         "type": "mixed", "query": {"language": "en-US"}},
        {"id": "new-theatres", "kind": "TRENDING", "label": "New in Theatres", "path": "/discover/movie", "pages": 2, "type": "movie",
         "query": {**us_movie, "primary_release_date.gte": since_theatre, "primary_release_date.lte": today_iso,
                   "with_release_type": "2|3", "sort_by": "popularity.desc"}},
        {"id": "new-week", "kind": "TRENDING", "label": "New This Week", "path": "/discover/movie", "pages": 2, "type": "movie",
         "query": {**us_movie, "primary_release_date.gte": since_week, "primary_release_date.lte": today_iso,
                   "sort_by": "popularity.desc", "vote_count.gte": 15}},
        {"id": "airing-week", "kind": "TRENDING", "label": "Airing This Week", "path": "/discover/tv", "pages": 2, "type": "tv",
         "query": {**us_tv, "air_date.gte": since_airing, "air_date.lte": today_iso,
                   "sort_by": "popularity.desc", "vote_count.gte": 15}},
        # Popular / top rated, US English pools, both types
        {"id": "popular-movie", "kind": "POPULAR", "label": "Popular Movies", "path": "/discover/movie", "pages": 3, "type": "movie",
         "query": {**us_movie, "sort_by": "popularity.desc", "vote_count.gte": 100}},
        {"id": "popular-tv", "kind": "POPULAR", "label": "Popular Series", "path": "/discover/tv", "pages": 3, "type": "tv",
         "query": {**us_tv, "sort_by": "popularity.desc", "vote_count.gte": 100}},
        {"id": "top-movie", "kind": "POPULAR", "label": "Top Rated Movies", "path": "/discover/movie", "pages": 3, "type": "movie",
         "query": {**us_movie, "sort_by": "vote_average.desc", "vote_count.gte": 1500}},
        {"id": "top-tv", "kind": "POPULAR", "label": "Top Rated Series", "path": "/discover/tv", "pages": 3, "type": "tv",
         "query": {**us_tv, "sort_by": "vote_average.desc", "vote_count.gte": 500}},
    ]
    # Broad genres, one row each, per type. Ids are TMDB's own.
    movie_genres = {28: "Action", 12: "Adventure", 16: "Animation", 35: "Comedy", 80: "Crime", 99: "Documentary", 18: "Drama",
                    10751: "Family", 14: "Fantasy", 27: "Horror", 9648: "Mystery", 10749: "Romance", 878: "Science Fiction",
                    53: "Thriller", 10752: "War", 37: "Western"}
    tv_genres = {10759: "Action & Adventure", 16: "Animation", 35: "Comedy", 80: "Crime", 99: "Documentary", 18: "Drama",
                 10751: "Family", 9648: "Mystery", 10765: "Sci-Fi & Fantasy", 10768: "War & Politics", 37: "Western", 10764: "Reality"}
    for gid, name in movie_genres.items():
        rows.append({"id": f"genre-movie-{gid}", "kind": "GENRE", "label": f"{name} Movies", "path": "/discover/movie", "pages": 2,
                     "type": "movie", "genre": gid,
                     "query": {**us_movie, "with_genres": str(gid), "sort_by": "popularity.desc", "vote_count.gte": 200}})
    for gid, name in tv_genres.items():
        tv_q = {**us_tv, "with_genres": str(gid), "sort_by": "popularity.desc", "vote_count.gte": 100}
        if gid == 10764:
            tv_q["without_genres"] = "10767,10763,10766"
        rows.append({"id": f"genre-tv-{gid}", "kind": "GENRE", "label": f"{name} Series", "path": "/discover/tv", "pages": 2,
                     "type": "tv", "genre": gid, "query": tv_q})
    # Micro-genres: genre x era, the signature rows. Only the pairings a viewer would name.
    eras = [("80s", "1980-01-01", "1989-12-31"), ("90s", "1990-01-01", "1999-12-31"),
            ("2000s", "2000-01-01", "2009-12-31"), ("2010s", "2010-01-01", "2019-12-31")]
    micro = [(80, "Crime"), (878, "Sci-Fi"), (27, "Horror"), (35, "Comedy"), (28, "Action"), (53, "Thriller"), (16, "Animated")]
    for era, lo, hi in eras:
        for gid, name in micro:
            rows.append({"id": f"micro-movie-{gid}-{era}", "kind": "MICRO_GENRE", "label": f"{name} from the {era}", "path": "/discover/movie",
                         "pages": 1, "type": "movie", "genre": gid, "era": era,
                         "query": {**us_movie, "with_genres": str(gid), "primary_release_date.gte": lo, "primary_release_date.lte": hi,
                                   "sort_by": "vote_average.desc", "vote_count.gte": 400}})
    # Classics by decade, by how many people have voted: the titles everyone has seen, which popularity lists forget.
    for decade in (1970, 1980, 1990, 2000, 2010):
        rows.append({"id": f"classics-movie-{decade}s", "kind": "MICRO_GENRE", "label": f"Classics of the {str(decade)[2:]}s", "path": "/discover/movie",
                     "pages": 2, "type": "movie", "era": f"{str(decade)[2:]}s",
                     "query": {**us_movie, "primary_release_date.gte": f"{decade}-01-01", "primary_release_date.lte": f"{decade + 9}-12-31",
                               "sort_by": "vote_count.desc", "vote_count.gte": 1000}})
    for decade in (1990, 2000, 2010):
        rows.append({"id": f"classics-tv-{decade}s", "kind": "MICRO_GENRE", "label": f"Series of the {str(decade)[2:]}s", "path": "/discover/tv",
                     "pages": 1, "type": "tv", "era": f"{str(decade)[2:]}s",
                     "query": {**us_tv, "first_air_date.gte": f"{decade}-01-01", "first_air_date.lte": f"{decade + 9}-12-31",
                               "sort_by": "vote_count.desc", "vote_count.gte": 500}})
    # Hidden gems: well rated narrative films/series, not over-exposed, US English.
    rows.append({"id": "gems-movie", "kind": "MICRO_GENRE", "label": "Hidden Gems", "path": "/discover/movie", "pages": 2, "type": "movie",
                 "query": {**us_movie, "without_genres": "99,10402", "sort_by": "vote_average.desc", "vote_count.gte": 400, "vote_count.lte": 3500, "primary_release_date.gte": "2010-01-01"}})
    rows.append({"id": "gems-tv", "kind": "MICRO_GENRE", "label": "Hidden Gem Series", "path": "/discover/tv", "pages": 2, "type": "tv",
                 "query": {**us_tv, "without_genres": f"{TV_NO_CHATTER},99", "sort_by": "vote_average.desc", "vote_count.gte": 150, "vote_count.lte": 2000, "first_air_date.gte": "2010-01-01"}})
    # Dedicated row for indisputable US crossover international hits (Parasite, Squid Game, Dark, Money Heist, Oldboy...)
    rows.append({"id": "international-hits", "kind": "MICRO_GENRE", "label": "Acclaimed International", "path": "/discover/movie", "pages": 1, "type": "movie",
                 "allow_foreign": True,
                 "query": {"region": region, "watch_region": region, "include_adult": "false", "language": "en-US",
                           "with_original_language": "ko|es|fr|it|de|ja|pt|cn|sv", "sort_by": "vote_count.desc", "vote_count.gte": 5000, "vote_average.gte": 7.4}})
    return rows


# ------------------------------------------------------------------ TMDB client
class Tmdb:
    def __init__(self, key: str, cache: Path | None):
        self.key = key
        self.cache = cache
        self._lock = threading.Lock()
        self._next = 0.0
        self.calls = 0
        self.errors = 0

    def _pace(self) -> None:
        with self._lock:
            now = time.monotonic()
            wait = self._next - now
            self._next = max(now, self._next) + 1.0 / RATE_PER_S
        if wait > 0:
            time.sleep(wait)

    def get(self, path: str, **query) -> dict | None:
        query["api_key"] = self.key
        url = f"{API}{path}?{urllib.parse.urlencode(query)}"
        for attempt in range(RETRIES):
            self._pace()
            try:
                with urllib.request.urlopen(url, timeout=30) as r:
                    self.calls += 1
                    return json.load(r)
            except urllib.error.HTTPError as e:
                self.calls += 1
                if e.code == 404:
                    return None
                if e.code in (429, 500, 502, 503, 504):
                    time.sleep(1.5 * (attempt + 1))
                    continue
                self.errors += 1
                # The URL carries the key: log the path only.
                print(f"  http {e.code} on {path}", file=sys.stderr)
                return None
            except (urllib.error.URLError, TimeoutError, OSError):
                time.sleep(1.5 * (attempt + 1))
        self.errors += 1
        print(f"  gave up on {path}", file=sys.stderr)
        return None

    def title(self, kind: str, tid: int) -> dict | None:
        """One call per title: details, images (en + textless), external ids, keywords, recommendations,
        certifications and credits, exactly as the box's own detailsFor does it."""
        if self.cache:
            p = self.cache / f"{kind}-{tid}.json"
            if p.exists():
                return json.loads(p.read_text(encoding="utf-8"))
        extra = "release_dates" if kind == "movie" else "content_ratings"
        j = self.get(f"/{kind}/{tid}", append_to_response=f"images,external_ids,keywords,recommendations,credits,{extra}",
                     include_image_language="en,null")
        if j is not None and self.cache:
            self.cache.mkdir(parents=True, exist_ok=True)
            (self.cache / f"{kind}-{tid}.json").write_text(json.dumps(j), encoding="utf-8")
        return j


# ------------------------------------------------------------------ art rules
def pick_backdrop(images: dict, fallback: str | None) -> str | None:
    """Textless, 16:9, wide and well voted first; then any textless; then an English one; then whatever
    the list payload carried. A title is never left without a picture for want of a perfect one."""
    tiers: list[list[tuple]] = [[], [], []]
    for b in images.get("backdrops", []):
        w, h = b.get("width", 0), b.get("height", 0)
        if h == 0:
            continue
        votes = b.get("vote_count", 0)
        avg = b.get("vote_average", 0.0) if votes >= BACKDROP_VOTE_FLOOR else 0.0
        cand = (avg, votes, w, b["file_path"])
        if b.get("iso_639_1") is None:
            if w >= BACKDROP_MIN_W and abs(w / h - BACKDROP_ASPECT) <= BACKDROP_ASPECT_TOL:
                tiers[0].append(cand)
            else:
                tiers[1].append(cand)
        elif b.get("iso_639_1") == "en":
            tiers[2].append(cand)
    for tier in tiers:
        if tier:
            tier.sort(reverse=True)
            return tier[0][3]
    return fallback


def pick_logo(images: dict) -> str | None:
    cands = []
    for l in images.get("logos", []):
        path = l.get("file_path", "")
        if not path.endswith(".png") or l.get("iso_639_1") not in ("en", None):
            continue
        w, h = l.get("width", 0), l.get("height", 1)
        wide = 1 if h and w / h >= LOGO_WIDE_RATIO else 0
        cands.append((wide, l.get("vote_average", 0.0), l.get("vote_count", 0), path))
    if not cands:
        return None
    cands.sort(reverse=True)
    return cands[0][3]


def certification(kind: str, j: dict) -> str:
    if kind == "movie":
        for entry in j.get("release_dates", {}).get("results", []):
            if entry.get("iso_3166_1") == "US":
                for rd in entry.get("release_dates", []):
                    c = rd.get("certification", "").strip()
                    if c:
                        return c
    else:
        for entry in j.get("content_ratings", {}).get("results", []):
            if entry.get("iso_3166_1") == "US" and entry.get("rating"):
                return entry["rating"]
    return ""


def quality_prior(avg: float, votes: int) -> float:
    v = float(votes)
    return (v / (v + PRIOR_WEIGHT)) * avg + (PRIOR_WEIGHT / (v + PRIOR_WEIGHT)) * GLOBAL_MEAN


# ------------------------------------------------------------------ IMDb ratings (same dataset the box carries)
def imdb_ratings(cache: Path | None) -> dict[str, float]:
    """tconst -> rating, for titles with at least IMDB_VOTE_FLOOR votes. Licence: personal, non-commercial;
    see tools/make_imdb_index.py. Skipped, with an empty map, when the download fails."""
    src = None
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
        src = cache / "title.ratings.tsv.gz"
        if not src.exists() or time.time() - src.stat().st_mtime > 86400:
            try:
                urllib.request.urlretrieve(IMDB_RATINGS, src)
            except Exception as e:  # noqa: BLE001
                print(f"  imdb ratings download failed: {type(e).__name__}", file=sys.stderr)
                return {}
    else:
        try:
            src = Path("title.ratings.tsv.gz")
            urllib.request.urlretrieve(IMDB_RATINGS, src)
        except Exception as e:  # noqa: BLE001
            print(f"  imdb ratings download failed: {type(e).__name__}", file=sys.stderr)
            return {}
    out: dict[str, float] = {}
    with gzip.open(src, "rt", encoding="utf-8") as f:
        next(f)
        for line in f:
            tconst, rating, votes = line.rstrip("\n").split("\t")
            if int(votes) >= IMDB_VOTE_FLOOR:
                out[tconst] = float(rating)
    return out


# ------------------------------------------------------------------ US gate & daily lead rotation
def passes_us_language_gate(entry: dict, policy: dict) -> bool:
    """US-tuned language filter: keep all English / US-origin titles, plus only indisputable US mainstream crossovers."""
    if entry.get("ol") == "en" or "US" in (entry.get("oc") or []):
        return True
    # Drop foreign soaps/news/talk/reality from general US feeds.
    if any(g in CHATTER_GENRES for g in (entry.get("g") or [])):
        return False
    va = float(entry.get("va") or 0.0)
    vc = int(entry.get("vc") or 0)
    ir = entry.get("ir")
    cert = (entry.get("cert") or "").strip()
    if va < float(policy.get("crossover_min_rating", FOREIGN_MIN_RATING)):
        return False
    # Must have a real US rating (not blank/NR) or massive global recognition (>= 8000 votes).
    has_us_release = (cert != "" and cert != "NR") or vc >= 8000
    if not has_us_release:
        return False
    if entry.get("t") == "tv":
        return (
            vc >= int(policy.get("crossover_tv_votes", FOREIGN_TV_VOTE_FLOOR))
            and ir is not None
            and float(ir) >= float(policy.get("crossover_min_tv_imdb", FOREIGN_MIN_TV_IMDB))
        )
    # Movies: classic crossovers OR recent acclaimed US theatrical hits (e.g. Godzilla Minus One).
    min_imdb = float(policy.get("crossover_min_movie_imdb", FOREIGN_MIN_MOVIE_IMDB))
    if ir is None or float(ir) < min_imdb:
        return False
    if vc >= int(policy.get("crossover_movie_votes", FOREIGN_VOTE_FLOOR)):
        return True
    year_s = entry.get("y") or ""
    year = int(year_s) if year_s.isdigit() else 0
    return (
        vc >= int(policy.get("crossover_recent_movie_votes", FOREIGN_RECENT_MOVIE_VOTES))
        and year >= int(policy.get("crossover_recent_year", FOREIGN_RECENT_YEAR))
        and cert in US_THEATRICAL_CERTS
    )


def _daily_draw(pool: list[str], weights: list[float], n: int, day_key: int, salt: str) -> list[str]:
    """Deterministic weighted sample without replacement for (day_key, salt)."""
    digest = hashlib.sha256(f"{day_key}:{salt}".encode("utf-8")).digest()
    rng = random.Random(int.from_bytes(digest[:8], "big"))
    left = list(zip(pool, weights))
    out: list[str] = []
    while len(out) < n and left:
        tot = sum(w for _, w in left)
        if tot <= 0:
            out.append(left.pop(0)[0])
            continue
        r = rng.random() * tot
        pick = len(left) - 1
        for i, (_, w) in enumerate(left):
            r -= w
            if r <= 0:
                pick = i
                break
        out.append(left.pop(pick)[0])
    return out


def rotate_row_members(
    row_id: str,
    members: list[str],
    catalog: dict[str, dict],
    day_key: int,
    control: dict,
    allow_foreign: bool = False,
) -> list[str]:
    """Enforce blocked keys, US per-row foreign cap, editorial boosts, and relevance-preserving daily lead rotation."""
    blocked = set(control.get("blocked_keys") or [])
    boosted = control.get("boosted_keys") or {}
    policy = control.get("foreign_policy") or {}
    max_non_en = int(policy.get("max_non_en_per_row", MAX_NON_EN_PER_ROW))

    # 1. Filter blocked keys & enforce per-row non-English cap on general US rows.
    filtered: list[str] = []
    non_en_count = 0
    for k in members:
        if k in blocked or k not in catalog:
            continue
        ol = catalog[k].get("ol")
        if not allow_foreign and ol and ol != "en":
            if non_en_count >= max_non_en:
                continue
            non_en_count += 1
        filtered.append(k)

    rot = control.get("rotation") or {}
    if not rot.get("enabled", True) or len(filtered) <= 6:
        return filtered

    # 2. Relevance-preserving daily lead rotation:
    # Draw today's lead slice from the top `lead_pool` relevant members, demoting yesterday's top 5 so
    # consecutive daily builds visibly refresh what leads each row without dropping relevance.
    is_chart = row_id == "trending-day"
    lead_pool_n = min(len(filtered), 12 if is_chart else int(rot.get("lead_pool", 18)))
    temp = 2.8 if is_chart else float(rot.get("temperature", 2.2))
    lead_n = min(lead_pool_n, 10)
    pool = filtered[:lead_pool_n]
    tail = filtered[lead_pool_n:]

    def base_weights(items: list[str]) -> list[float]:
        ws: list[float] = []
        n = max(1, len(items))
        for idx, k in enumerate(items):
            rank_score = 1.0 - 0.55 * (idx / n)
            q = float(catalog[k].get("q") or 6.4) / 10.0
            boost = float(boosted.get(k, 1.0))
            w = max(0.05, (0.65 * rank_score + 0.35 * q) * boost)
            ws.append(w ** temp)
        return ws

    bw = base_weights(pool)
    # Deterministic yesterday's top 5 (stateless — works cleanly in nightly GitHub Actions without extra files).
    yday_top = _daily_draw(pool, bw, min(5, lead_n), day_key - 1, row_id)
    yday_pen = {k: (0.20 if i == 0 else 0.42) for i, k in enumerate(yday_top)}
    today_w = [w * yday_pen.get(k, 1.0) for k, w in zip(pool, bw)]
    drawn = _daily_draw(pool, today_w, lead_n, day_key, row_id)
    drawn_set = set(drawn)
    remainder = [k for k in pool if k not in drawn_set] + tail
    return drawn + remainder


# ------------------------------------------------------------------ build
def popular_index(tmdb: "Tmdb", today: date, region: str = "US") -> list[dict]:
    """Discover, by popularity, with at least 50 votes (and the last RECENT_DAYS of releases with fewer): name, year, kind, backdrop, popularity, vote, alternate
    name and genre ids per title. About 650 KB raw, 150 KB gzipped."""
    jobs = [(kind, n, False) for kind, count in POPULAR_PAGES.items() for n in range(1, count + 1)]
    jobs += [(kind, n, True) for kind in POPULAR_PAGES for n in range(1, RECENT_PAGES + 1)]
    since = (today - timedelta(days=RECENT_DAYS)).isoformat()

    def page(job: tuple[str, int, bool]) -> list[dict]:
        kind, n, recent = job
        if recent:
            field = "primary_release_date" if kind == "movie" else "first_air_date"
            q = {"vote_count.gte": RECENT_MIN_VOTES, f"{field}.gte": since, f"{field}.lte": today.isoformat(), "watch_region": region}
            if kind == "movie":
                q["region"] = region
        else:
            q = {"vote_count.gte": 50}
        j = tmdb.get(f"/discover/{kind}", sort_by="popularity.desc", page=n, include_adult="false", language="en-US", **q)
        if not j:
            return []
        return [{"id": f"{kind}-{it['id']}", "t": kind, "n": it.get("title") or it.get("name") or "",
                 "y": (it.get("release_date") or it.get("first_air_date") or "")[:4], "bd": it.get("backdrop_path"),
                 "pop": round(it.get("popularity", 0), 1), "va": round(it.get("vote_average", 0), 1),
                 "alt": it.get("original_title") or it.get("original_name") or "", "gi": it.get("genre_ids", []),
                 "ol": it.get("original_language"), "oc": it.get("origin_country") or []}
                for it in j.get("results", []) if it.get("backdrop_path") and (it.get("title") or it.get("name"))]

    out: list[dict] = []
    seen: set[str] = set()
    with ThreadPoolExecutor(max_workers=WORKERS) as pool:
        for lst in pool.map(page, jobs):
            for it in lst:
                if it["id"] not in seen:
                    seen.add(it["id"])
                    out.append(it)
    return out


def _find_tmdb_key() -> str | None:
    key = os.environ.get("TMDB_API_KEY")
    if key:
        return key.strip()
    for lp in (Path("local.properties"), Path("C:/Dev/NMLauncher/local.properties")):
        if lp.exists():
            for line in lp.read_text(encoding="utf-8").splitlines():
                m = re.match(r"\s*(tmdb[._]?api[._]?key|TMDB_API_KEY|tmdbKey|tmdb\.key)\s*=\s*(.+)", line, re.I)
                if m:
                    return m.group(2).strip().strip('"')
    return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True)
    ap.add_argument("--cache", default=None, help="directory for per-title responses and the IMDb dataset")
    ap.add_argument("--limit", type=int, default=0, help="only the first N titles of the universe (smoke run)")
    ap.add_argument("--date", default=None, help="override build date YYYY-MM-DD (for deterministic daily simulation)")
    ap.add_argument("--control", default=None, help="path to editorial/fleet control JSON (default tools/flix_feed/control.json)")
    ap.add_argument("--skip-popular", action="store_true", help="skip building popular.json (faster for row/day simulations)")
    args = ap.parse_args()

    key = _find_tmdb_key()
    if not key:
        print("no TMDB key: set TMDB_API_KEY or put it in local.properties", file=sys.stderr)
        return 2

    control = load_control(Path(args.control) if args.control else None)
    region = str(control.get("region") or "US").upper()
    policy = control.get("foreign_policy") or {}
    blocked_keys = set(control.get("blocked_keys") or [])

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    cache = Path(args.cache) if args.cache else None
    tmdb = Tmdb(key, cache)
    today = date.fromisoformat(args.date) if args.date else date.today()
    day_key = (today - date(1970, 1, 1)).days
    started = time.monotonic()

    # 1. Cohorts -> universe. Each cohort remembers its member ids in the order TMDB returned them.
    rows = cohorts(today, region=region)
    universe: dict[str, tuple[str, int]] = {}
    for row in rows:
        members: list[str] = []
        for page in range(1, row["pages"] + 1):
            j = tmdb.get(row["path"], page=page, **row.get("query", {}))
            if not j:
                break
            for item in j.get("results", []):
                mt = item.get("media_type") or row["type"]
                if mt not in ("movie", "tv"):
                    continue
                if not item.get("backdrop_path") and not item.get("poster_path"):
                    continue
                k = f"{mt}-{item['id']}"
                universe.setdefault(k, (mt, item["id"]))
                if k not in members:
                    members.append(k)
        # Enrich international-hits with top US-crossover TV series (Squid Game, Dark, Money Heist) too.
        if row["id"] == "international-hits":
            j_tv = tmdb.get(
                "/discover/tv",
                page=1,
                watch_region=region,
                include_adult="false",
                language="en-US",
                with_original_language="ko|es|fr|de|ja|it|pt|sv",
                without_genres=TV_NO_CHATTER,
                sort_by="vote_count.desc",
                **{"vote_count.gte": 5000, "vote_average.gte": 7.5},
            )
            for item in (j_tv or {}).get("results", []):
                if not item.get("backdrop_path") and not item.get("poster_path"):
                    continue
                k = f"tv-{item['id']}"
                universe.setdefault(k, ("tv", item["id"]))
                if k not in members:
                    members.append(k)
            row["type"] = "mixed"
        row["members"] = members

    # Editorial featured rows and pinned hero from control.json also enter the universe.
    for fr in control.get("featured_rows") or []:
        f_members = [k for k in (fr.get("members") or []) if isinstance(k, str) and "-" in k]
        for k in f_members:
            kind, tid_s = k.split("-", 1)
            if kind in ("movie", "tv") and tid_s.isdigit():
                universe.setdefault(k, (kind, int(tid_s)))
        if f_members:
            rows.append({
                "id": fr.get("id") or f"featured-{len(rows)}",
                "kind": fr.get("kind") or "MICRO_GENRE",
                "label": fr.get("label") or "Featured",
                "type": fr.get("type") or "mixed",
                "allow_foreign": True,
                "members": f_members,
            })
    pinned = control.get("pinned_hero")
    if isinstance(pinned, str) and "-" in pinned:
        pkind, ptid = pinned.split("-", 1)
        if pkind in ("movie", "tv") and ptid.isdigit():
            universe.setdefault(pinned, (pkind, int(ptid)))

    keys = list(universe)
    if args.limit:
        keys = keys[: args.limit]
    print(f"universe {len(universe)} titles from {len(rows)} cohorts ({region}, {today.isoformat()}), building {len(keys)}")

    # 2. One call per title, paced, in parallel.
    ratings = imdb_ratings(cache)
    print(f"imdb ratings loaded: {len(ratings)}")
    catalog: dict[str, dict] = {}
    missing_backdrop = 0
    missing_logo = 0

    def build(k: str) -> tuple[str, dict | None]:
        kind, tid = universe[k]
        j = tmdb.title(kind, tid)
        if not j:
            return k, None
        images = j.get("images", {})
        backdrop = pick_backdrop(images, j.get("backdrop_path"))
        logo = pick_logo(images)
        kw = j.get("keywords", {})
        kws = kw.get("keywords") or kw.get("results") or []
        recs = [f"{r.get('media_type') or kind}-{r['id']}" for r in j.get("recommendations", {}).get("results", [])]
        imdb_id = j.get("imdb_id") or j.get("external_ids", {}).get("imdb_id")
        release = j.get("release_date") or j.get("first_air_date") or ""
        runtime = j.get("runtime") or (j.get("episode_run_time") or [None])[0]
        entry = {
            "t": kind,
            "n": j.get("title") or j.get("name") or "",
            "y": release[:4],
            "d": release,
            "g": [g["name"] for g in j.get("genres", [])],
            "k": [x["name"] for x in kws[:KEYWORDS_MAX]],
            "va": round(j.get("vote_average", 0.0), 2),
            "vc": j.get("vote_count", 0),
            "q": round(quality_prior(j.get("vote_average", 0.0), j.get("vote_count", 0)), 3),
            "pop": round(j.get("popularity", 0.0), 1),
            "cert": certification(kind, j),
            "rt": runtime,
            "seasons": j.get("number_of_seasons"),
            "col": (j.get("belongs_to_collection") or {}).get("id"),
            # Names and character names, not ids: the box's search matches both without a request.
            "cast": [{"n": c.get("name", ""), "c": c.get("character", "")} for c in j.get("credits", {}).get("cast", [])[:CAST_MAX]],
            "dir": ([c.get("name", "") for c in j.get("credits", {}).get("crew", []) if c.get("job") == "Director"]
                    + [c.get("name", "") for c in j.get("created_by", [])])[:DIRECTORS_MAX],
            "imdb": imdb_id,
            "ir": ratings.get(imdb_id) if imdb_id else None,
            "o": (j.get("overview") or "")[:OVERVIEW_CHARS],
            "bd": backdrop,
            "lg": logo,
            "ps": j.get("poster_path"),
            "rec": recs[:RECS_MAX],
            # The anime wall's facts (2026-10-04): the original language and the origin countries.
            "ol": j.get("original_language"),
            "oc": j.get("origin_country") or [c.get("iso_3166_1") for c in j.get("production_countries", [])][:3],
            # A series' newest and next episode dates: the New Episodes row's clock.
            "la": (j.get("last_episode_to_air") or {}).get("air_date"),
            "ne": (j.get("next_episode_to_air") or {}).get("air_date"),
        }
        return k, entry

    dropped_short = 0
    dropped_blank = 0
    dropped_anime = 0
    dropped_regional = 0
    dropped_blocked = 0
    anime_ids: list[str] = []

    def is_anime(entry: dict) -> bool:
        """Japanese-origin animation: the genre, and the language or the country or the keyword says Japan."""
        if "Animation" not in entry["g"]:
            return False
        return entry.get("ol") == "ja" or "JP" in (entry.get("oc") or []) or ANIME_KEYWORD in [x.lower() for x in entry["k"]]

    def take_wave(wave_keys: list[str]) -> None:
        nonlocal dropped_short, dropped_blank, dropped_anime, dropped_regional, dropped_blocked, missing_backdrop, missing_logo
        with ThreadPoolExecutor(max_workers=WORKERS) as pool:
            for i, (k, entry) in enumerate(pool.map(build, wave_keys), 1):
                if entry is None:
                    continue
                if k in blocked_keys:
                    dropped_blocked += 1
                    continue
                # Not shown at all: a short, or a title with nothing to draw.
                if entry["t"] == "movie" and entry["rt"] is not None and entry["rt"] < MOVIE_MIN_RUNTIME:
                    dropped_short += 1
                    continue
                if entry["bd"] is None and entry["ps"] is None:
                    dropped_blank += 1
                    continue
                # The anime wall: the films app never carries anime (NMKai has its own feed). Its ids are
                # published beside the catalogue so the box's search can refuse them from TMDB's answers too.
                if is_anime(entry):
                    dropped_anime += 1
                    anime_ids.append(k)
                    continue
                # US language gate: keep English/US titles and only genuine US crossover hits (Parasite, Squid Game, Dark...).
                if not passes_us_language_gate(entry, policy):
                    dropped_regional += 1
                    continue
                if entry["bd"] is None:
                    missing_backdrop += 1
                if entry["lg"] is None:
                    missing_logo += 1
                catalog[k] = entry
                if i % 100 == 0:
                    print(f"  {i}/{len(wave_keys)} titles, {tmdb.calls} calls, {time.monotonic() - started:.0f}s")

    take_wave(keys)
    # The second wave: what the first wave recommends. One head of popular titles recommends its neighbours, which
    # is where the universe stops being one list (2026-10-04).
    if not args.limit:
        counts: dict[str, int] = {}
        for entry in catalog.values():
            for r in entry["rec"]:
                if r not in universe:
                    counts[r] = counts.get(r, 0) + 1
        wave2 = [k for k, _ in sorted(counts.items(), key=lambda kv: -kv[1])[:RECOMMENDED_WAVE]]
        for k in wave2:
            kind, tid = k.split("-", 1)
            universe[k] = (kind, int(tid))
        print(f"second wave: {len(wave2)} recommended titles")
        take_wave(wave2)
    # 3. Candidate rows: US-filtered, daily-rotated members; the box personalises on top.
    # Recommendations are trimmed to the universe so a "Because you watched" row never needs a call.
    for entry in catalog.values():
        entry["rec"] = [r for r in entry["rec"] if r in catalog]
    candidates = [
        {"id": r["id"], "kind": r["kind"], "label": r["label"], "type": r["type"],
         **({"genre": r["genre"]} if "genre" in r else {}), **({"era": r["era"]} if "era" in r else {}),
         "members": rotate_row_members(r["id"], r["members"], catalog, day_key, control, allow_foreign=bool(r.get("allow_foreign")))}
        for r in rows
    ]
    candidates = [c for c in candidates if len(c["members"]) >= 6]

    # 3b. The popular name index: the most popular titles anywhere, names only, so the search's instant layer
    # answers "joh" with John Wick before any request, whether or not the rows carry it.
    popular = [] if args.skip_popular else popular_index(tmdb, today, region=region)
    print(f"popular index: {len(popular)} titles")

    # 4. Write. Compact JSON; the box reads it with JsonReader.
    generated = datetime.combine(today, datetime.now(timezone.utc).timetz()).isoformat(timespec="seconds")
    planner_control = {
        "version": control.get("version", 1),
        "region": region,
        "day": today.isoformat(),
        "pinned_hero": control.get("pinned_hero"),
        "blocked_keys": sorted(blocked_keys),
        "boosted_keys": control.get("boosted_keys") or {},
        "planner": control.get("planner") or {},
    }
    catalog_doc = {"generated_utc": generated, "image_base": IMAGE, "sizes": {"card": SIZE_CARD, "backdrop": SIZE_BACKDROP,
                   "logo": SIZE_LOGO, "poster": SIZE_POSTER}, "titles": catalog}
    rows_doc = {"generated_utc": generated, "control": planner_control, "rows": candidates}
    popular_doc = {"generated_utc": generated, "titles": popular}
    (out / "catalog.json").write_text(json.dumps(catalog_doc, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
    (out / "rows.json").write_text(json.dumps(rows_doc, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
    if not args.skip_popular:
        (out / "popular.json").write_text(json.dumps(popular_doc, separators=(",", ":"), ensure_ascii=False), encoding="utf-8")
    (out / "anime_ids.json").write_text(json.dumps({"generated_utc": generated, "ids": sorted(anime_ids)}, separators=(",", ":")), encoding="utf-8")
    print(f"anime dropped from the films feed: {dropped_anime}; regional titles dropped by US gate: {dropped_regional}; blocked: {dropped_blocked}")
    raw = (out / "catalog.json").stat().st_size
    gz = len(gzip.compress((out / "catalog.json").read_bytes()))
    non_en_catalog = sum(1 for e in catalog.values() if e.get("ol") and e.get("ol") != "en")
    vis_total = sum(min(10, len(c["members"])) for c in candidates if c["id"] != "international-hits")
    vis_non_en = sum(
        sum(1 for m in c["members"][:10] if catalog[m].get("ol") and catalog[m].get("ol") != "en")
        for c in candidates if c["id"] != "international-hits"
    )
    report = {
        "generated_utc": generated,
        "region": region,
        "build_date": today.isoformat(),
        "universe": len(universe),
        "built": len(catalog),
        "non_en_catalog": non_en_catalog,
        "non_en_catalog_pct": round(100.0 * non_en_catalog / max(1, len(catalog)), 2),
        "visible_top10_non_en": vis_non_en,
        "visible_top10_total": vis_total,
        "visible_top10_non_en_pct": round(100.0 * vis_non_en / max(1, vis_total), 2),
        "cohorts": len(rows),
        "candidate_rows": len(candidates),
        "missing_backdrop": missing_backdrop,
        "dropped_short": dropped_short,
        "dropped_blank": dropped_blank,
        "dropped_anime": dropped_anime,
        "dropped_regional": dropped_regional,
        "dropped_blocked": dropped_blocked,
        "missing_logo": missing_logo,
        "imdb_rated": sum(1 for e in catalog.values() if e["ir"] is not None),
        "tmdb_calls": tmdb.calls,
        "tmdb_errors": tmdb.errors,
        "catalog_bytes": raw,
        "catalog_gzip_bytes": gz,
        "seconds": round(time.monotonic() - started),
        "thin_rows": [c["id"] for c in candidates if len(c["members"]) < 10],
    }
    (out / "report.json").write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
