"""Lemma section names used as tree-transformer class labels."""

from __future__ import annotations

from pathlib import Path


def lemma_sections(lemma_root: str | Path) -> list[str]:
    """Folder names under `Lemma/`."""
    root = Path(lemma_root)
    return sorted(path.name for path in root.iterdir() if path.is_dir())
