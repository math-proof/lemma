module
public import Mathlib
public import Def.Combinatorics.Young.LittlewoodRichardson.Part17
public import Def.Combinatorics.Enumerative.Partition.NPartition.Part9
public import Def.GroupTheory.Perm.Basics.Part4
public import Instance.Decidable.IsInvolution
public import Theorem.MvPolynomial.LittlewoodRichardson
public import Theorem.Combinatorics.Young.SchurBasics.Part5
public import Instance.CoeFun.SkewYoungTableauLamMu.Fun_FunctionProdFin_Nat


public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# Schur Polynomials

This file formalizes the basics of Schur polynomials, including:
- Alternants and the ρ vector
- Young diagrams for N-partitions
- Semistandard Young tableaux (SSYT)
- Schur polynomials as sums over SSYT
- Skew Young diagrams and skew Schur polynomials

The main result is that Schur polynomials are symmetric (Theorem `thm.sf.schur-symm` and
`thm.sf.skew-schur-symm` in the source).

## Main Definitions

- `NPartition N`: An N-partition is an N-tuple of natural numbers that is weakly decreasing
- `rhoVector N`: The N-tuple (N-1, N-2, ..., 0)
- `alternant α`: The alternant a_α = det(x_i^{α_j})
- `NPartition.youngDiagram`: The Young diagram Y(λ) of an N-partition λ
- `SSYT`: Semistandard Young tableaux of shape λ
- `schurPoly`: The Schur polynomial s_λ
- `SkewYoungDiagram`: Skew Young diagrams Y(λ/μ)
- `skewSchurPoly`: The skew Schur polynomial s_{λ/μ}

## References

Based on the LaTeX source `AlgebraicCombinatorics/tex/SymmetricFunctions/SchurBasics.tex`

## Tags

Schur polynomial, Young diagram, semistandard tableau, alternant, symmetric polynomial
-/
noncomputable section

open Finset Matrix Polynomial MvPolynomial BigOperators

open scoped Classical

variable (N : ℕ) [NeZero N]

variable {R : Type*} [CommRing R]

namespace SkewYoungTableau

variable {N : ℕ} [NeZero N] {lam mu : NPartition N}

/-- The empty skew tableau when lam = mu -/
def empty (lam : NPartition N) : SkewYoungTableau lam lam where
  entry := fun _ => 0
  support := fun _ _ => rfl

/-- The number of cells in a skew Young tableau -/
def size (_T : SkewYoungTableau lam mu) : ℕ :=
  (skewYoungDiagram lam mu).card

/-- Entry at a specific row and column -/
def entryAt (T : SkewYoungTableau lam mu) (i : Fin N) (j : ℕ) : Fin N :=
  T.entry (i, j)

/-- A skew tableau is nonempty if the skew diagram is nonempty -/
def Nonempty (_T : SkewYoungTableau lam mu) : Prop :=
  (skewYoungDiagram lam mu).Nonempty

end SkewYoungTableau
end
