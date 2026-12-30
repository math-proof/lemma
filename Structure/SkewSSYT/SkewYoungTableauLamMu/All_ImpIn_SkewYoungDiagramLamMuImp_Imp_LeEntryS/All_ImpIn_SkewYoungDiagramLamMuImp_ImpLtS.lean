/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
module

public import Def.Combinatorics.Young.SchurBasics.Part8

public section

/-- A semistandard skew Young tableau is a skew tableau where:
    - entries increase weakly along each row (left to right)
    - entries increase strictly down each column (top to bottom)
    Definition \ref{def.sf.skew-ssyt} in the source.

    **Note:** This is one of two SkewSSYT definitions in this project:
    - **This definition** (`SchurBasics.SkewSSYT`): Uses `entry : Fin N × ℕ → Fin N` with a
      support condition. Extends `SkewYoungTableau`. Takes `lam mu : NPartition N` as separate
      arguments. Requires `[NeZero N]`. Field names: `row_weak`, `col_strict`.
    - **Alternative definition** (`SymmetricFunctions.SkewSSYT` in `PieriJacobiTrudi.lean`):
      Uses dependent types. Takes `s : SkewPartition N` as a single bundled argument.
      No `[NeZero N]` requirement. Field names: `rowWeak`, `colStrict`.

    See `SSYTEquiv.lean` for conversions between representations. -/
structure SkewSSYT {N : ℕ} [NeZero N] (lam mu : NPartition N) extends SkewYoungTableau lam mu where
  /-- Entries increase weakly along rows -/
  row_weak : ∀ i : Fin N, ∀ j₁ j₂ : ℕ,
    (i, j₁) ∈ skewYoungDiagram lam mu → (i, j₂) ∈ skewYoungDiagram lam mu → j₁ < j₂ →
    entry (i, j₁) ≤ entry (i, j₂)
  /-- Entries increase strictly down columns -/
  col_strict : ∀ i₁ i₂ : Fin N, ∀ j : ℕ,
    (i₁, j) ∈ skewYoungDiagram lam mu → (i₂, j) ∈ skewYoungDiagram lam mu → i₁ < i₂ →
    entry (i₁, j) < entry (i₂, j)
