"""Lemma section names used as tree-transformer class labels."""

from __future__ import annotations

from pathlib import Path

# Stable output order for new classifiers, independent of corpus sizes.
LEMMA_SECTIONS = (
    "Bool", "Category", "Complex", "Fin", "Finset", "Hyperreal", "Ideal",
    "Int", "List", "Matrix", "Measure", "MvPolynomial", "Nat", "Polynomial",
    "PowerSeries", "Random", "Rat", "Real", "Scheme", "Set", "SimpleGraph",
    "Submodule", "Tensor", "Vector", "WeierstrassCurve",
)


def lemma_sections(lemma_root: str | Path) -> list[str]:
    """Return sections containing at least one non-echo Lean source."""
    root = Path(lemma_root)
    return sorted(
        path.name for path in root.iterdir()
        if path.is_dir() and any(
            not file.name.endswith(".echo.lean") and file.is_file()
            for file in path.rglob("*.lean")
        )
    )
