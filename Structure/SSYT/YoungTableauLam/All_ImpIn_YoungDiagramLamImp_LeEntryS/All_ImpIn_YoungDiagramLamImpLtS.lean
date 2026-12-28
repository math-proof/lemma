/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.GroupTheory.Perm.Basics.Part4
public import Instance.Decidable.IsInvolution
public import Theorem.MvPolynomial.LittlewoodRichardson
public import Def.Combinatorics.Young.SchurBasics.Part3
@[expose] public section
open Finset Matrix Polynomial MvPolynomial BigOperators
open scoped Classical


variable (N : ℕ) [NeZero N]
variable {R : Type*} [CommRing R]
/-- A semistandard Young tableau (SSYT) is a tableau where:
    - entries increase weakly along each row (left to right)
    - entries increase strictly down each column (top to bottom)

    Definition \ref{def.sf.ssyt} in the source.

    Formally, a Young tableau T : Y(λ) → [N] is semistandard if and only if:
    - T(i, j) ≤ T(i, j+1) for any (i, j) ∈ Y(λ) with (i, j+1) ∈ Y(λ)
    - T(i, j) < T(i+1, j) for any (i, j) ∈ Y(λ) with (i+1, j) ∈ Y(λ)

    The set of all semistandard Young tableaux of shape λ is denoted SSYT(λ).

    **Note:** This is one of two SSYT definitions in this project:
    - **This definition** (`SchurBasics.SSYT`): Uses `entry : Fin N × ℕ → Fin N` with a support
      condition that entries outside the Young diagram are 0. Extends `YoungTableau`.
      Requires `[NeZero N]`. Field names: `row_weak`, `col_strict`.
    - **Alternative definition** (`SymmetricFunctions.SSYT` in `PieriJacobiTrudi.lean`): Uses
      dependent types `entries : (i : Fin N) → (j : Fin (lam.parts i)) → Fin N`. Standalone
      structure. No `[NeZero N]` requirement. Field names: `rowWeak`, `colStrict`.

    The equivalence between these definitions is established in `SSYTEquiv.lean` via
    `SSYTEquiv.ssytEquiv`. Use `SSYTEquiv.toSchurBasicsSSYT` and `SSYTEquiv.toSFSSYT`
    to convert between representations.

    **When to use which:**
    - Use this definition when working with cell coordinates `(i, j)` directly, or when
      extending the `YoungTableau` structure is beneficial.
    - Use `SymmetricFunctions.SSYT` when the dependent type ensures bounds checking at
      compile time, or when `[NeZero N]` is not available. -/
structure SSYT {N : ℕ} [NeZero N] (lam : NPartition N) extends YoungTableau lam where
  /-- Entries increase weakly along rows -/
  row_weak : ∀ i : Fin N, ∀ j₁ j₂ : ℕ, (i, j₂) ∈ lam.youngDiagram → j₁ < j₂ →
    entry (i, j₁) ≤ entry (i, j₂)
  /-- Entries increase strictly down columns -/
  col_strict : ∀ i₁ i₂ : Fin N, ∀ j : ℕ, (i₂, j) ∈ lam.youngDiagram → i₁ < i₂ →
    entry (i₁, j) < entry (i₂, j)
