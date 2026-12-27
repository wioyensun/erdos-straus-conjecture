"""Cross-platform repository path resolution helpers (stdlib only).

Allows every script in `src/python/` to run directly from the repo root or from
`src/python/` without assuming a flat directory layout.
"""

from __future__ import annotations

import os
from pathlib import Path

PY_DIR = Path(__file__).resolve().parent
REPO_ROOT = PY_DIR.parent.parent
DATA_DIR = REPO_ROOT / "data"
RUNTIME_DIR = REPO_ROOT / "archive_runtime"
BIN_DIR = RUNTIME_DIR / "bin"
WHEEL_DIR = RUNTIME_DIR / "wheels"
SHARDS_DIR = RUNTIME_DIR / "campaign_shards"


def data_dir(script_dir: Path | None = None) -> Path:
    """Return `REPO_ROOT/data` if present, else fall back to `script_dir` or `PY_DIR`."""
    if DATA_DIR.is_dir():
        return DATA_DIR
    return script_dir if script_dir is not None else PY_DIR


def resolve_data_file(filename: str, script_dir: Path | None = None) -> Path:
    """Locate a JSON/CSV/TSV data file in `data/` first, falling back to `script_dir`."""
    p = DATA_DIR / filename
    if p.exists():
        return p
    fallback_dir = script_dir if script_dir is not None else PY_DIR
    pf = fallback_dir / filename
    if pf.exists():
        return pf
    return p if DATA_DIR.is_dir() else pf


def resolve_wheel(name: str, script_dir: Path | None = None) -> Path:
    """Locate a `.bin` wheel file across explicit path, `archive_runtime/wheels`, `data/`, and `script_dir`."""
    candidate = Path(name)
    if candidate.is_absolute() or candidate.exists():
        return candidate
    fallback_dir = script_dir if script_dir is not None else PY_DIR
    for base in (WHEEL_DIR, RUNTIME_DIR, DATA_DIR, fallback_dir, REPO_ROOT):
        p = base / name
        if p.exists():
            return p
    return WHEEL_DIR / name


def resolve_exe(stem: str, override: str | None = None, script_dir: Path | None = None) -> Path:
    """Locate a compiled C engine binary cleanly on Windows, Linux, and macOS."""
    if override:
        p = Path(override)
        if p.exists():
            return p
        raise FileNotFoundError(f"Executable override not found: {p}")

    names = [stem]
    if os.name == "nt" and not stem.lower().endswith(".exe"):
        names = [stem + ".exe", stem]
    elif stem.lower().endswith(".exe"):
        names = [stem, stem[:-4]]

    fallback_dir = script_dir if script_dir is not None else PY_DIR
    bases = (BIN_DIR, RUNTIME_DIR, REPO_ROOT / "src" / "c", fallback_dir)
    for base in bases:
        for nm in names:
            p = base / nm
            if p.exists():
                return p

    raise FileNotFoundError(
        f"Executable '{stem}' not found in {BIN_DIR} or fallback paths. "
        f"Build it first with: make -C src/c"
    )


def resolve_shards_dir(subdir: str, state_dir: str | None = None) -> Path:
    """Resolve campaign shard directory consistently with `archive_runtime/campaign_shards`."""
    if state_dir:
        sd = Path(state_dir)
        if sd.is_absolute():
            return sd / subdir
        if state_dir == "campaign_shards":
            return SHARDS_DIR / subdir
        return REPO_ROOT / sd / subdir
    return SHARDS_DIR / subdir
