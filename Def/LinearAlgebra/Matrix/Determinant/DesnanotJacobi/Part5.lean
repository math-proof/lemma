module
public import Mathlib
public import Def.Data.Fin.SkipTwo
public import Def.LinearAlgebra.Matrix.Determinant.PermFinset
public import Theorem.Finset.PermFinset
public import Theorem.LinearAlgebra.Matrix.Determinant.DesnanotJacobi.Part4
open Matrix BigOperators Finset


@[expose] public section

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/
/-!
# Determinants: Factor Hunting and Desnanot-Jacobi Identity

This file formalizes results from the "Factor hunting" and "Desnanot-Jacobi and Dodgson
condensation" sections of the determinants chapter.

## Main definitions

* `vandermondeMat`: The Vandermonde matrix with entries `a i ^ (n - j)`
* `cauchyMat`: The Cauchy matrix with entries `1 / (x i + y j)`

## Main results

### Vandermonde determinant (Theorem thm.det.vander)
* `vandermonde_det_a`: det(aᵢⁿ⁻ʲ) = ∏_{i<j} (aᵢ - aⱼ)
* `vandermonde_det_b`: det(aⱼⁿ⁻ⁱ) = ∏_{i<j} (aᵢ - aⱼ)
* `vandermonde_det_c`: det(aᵢʲ⁻¹) = ∏_{j<i} (aᵢ - aⱼ)
* `vandermonde_det_d`: det(aⱼⁱ⁻¹) = ∏_{j<i} (aᵢ - aⱼ)

### Proposition prop.det.(xi+yj)n-1
* `det_sum_pow`: det((xᵢ + yⱼ)ⁿ⁻¹) = (∏ₖ C(n-1,k)) · (∏_{i<j}(xᵢ-xⱼ)) · (∏_{i<j}(yⱼ-yᵢ))

### Laplace expansion (Theorem thm.det.laplace)
* `det_laplace_row`: det A = ∑_q (-1)^(p+q) A_{p,q} det(A_{~p,~q})
* `det_laplace_col`: det A = ∑_p (-1)^(p+q) A_{p,q} det(A_{~p,~q})

### Proposition prop.det.laplace.0
* `det_laplace_row_zero`: 0 = ∑_q (-1)^(p+q) A_{r,q} det(A_{~p,~q}) when p ≠ r
* `det_laplace_col_zero`: 0 = ∑_p (-1)^(p+q) A_{p,r} det(A_{~p,~q}) when q ≠ r

### Adjugate matrix (Definition def.det.adj, Theorem thm.det.adj.inverse)
* `adjugate`: The adjugate (classical adjoint) of a matrix
* `adjugate_mul`: A · adj(A) = det(A) · I
* `mul_adjugate`: adj(A) · A = det(A) · I

### Desnanot-Jacobi identity (Theorem thm.det.des-jac-1, thm.det.des-jac-2)
* `desnanot_jacobi`: det(A) · det(A') = det(A_{~1,~1}) · det(A_{~n,~n}) - det(A_{~1,~n}) · det(A_{~n,~1})
* `desnanot_jacobi_general`: Generalization with arbitrary rows p,q and columns u,v

### Cauchy determinant (Theorem thm.det.cauchy)
* `cauchy_det`: det(1/(xᵢ+yⱼ)) = ∏_{i<j}((xᵢ-xⱼ)(yᵢ-yⱼ)) / ∏_{i,j}(xᵢ+yⱼ)

### Jacobi's complementary minor theorem (Theorem thm.det.jacobi-complement)
* `jacobi_complementary_minor`: det(sub_P^Q(adj A)) = (-1)^(sum P + sum Q) · (det A)^(|Q|-1) · det(sub_{~Q}^{~P} A)

## References

* Source: DesnanotJacobi.tex (Factor hunting and Desnanot-Jacobi sections)

## Implementation notes

Many of these results are already in Mathlib under `Matrix.det_vandermonde`, `Matrix.adjugate`,
`Matrix.det_laplace_row`, etc. This file provides the statements matching the textbook
presentation and connects them to Mathlib's API.
-/
/-!
## Fin.succAbove computation lemmas

These simp lemmas allow efficient computation of `Fin.succAbove` for concrete Fin types.
They are used throughout this file for determinant expansions involving submatrices.
All lemmas are proved by `rfl` for maximum efficiency.
-/
/-!
## Fin 3 product lemmas

These lemmas simplify products over pairs and singletons in `Fin 3`.
They are used in Cauchy determinant computations for the n = 3 case.
-/
namespace AlgebraicCombinatorics

namespace Determinants

variable {R : Type*} [CommRing R]

variable {n : ℕ}

section SuccAboveLemmas

end SuccAboveLemmas

section Fin3ProductLemmas

variable {R : Type*} [CommMonoid R]

end Fin3ProductLemmas

/-!
### Block Matrix Helpers for Complementary Minor (2×2 Corner Case)

These lemmas provide an alternative proof path for `complementary_minor_2x2_corner` using
block matrix techniques. The key idea is to permute the matrix A so that rows/columns
{0, last} come first, creating a block matrix where the Schur complement formula applies.

This breaks the circular dependency between `complementary_minor_2x2_corner` and
`desnanot_jacobi` for m ≥ 5 matrices. (The circular dependency has been resolved.)
-/

-- Note: desnanot_jacobi_6x6 is defined later in the file, after desnanot_jacobi_field,
-- to avoid circular dependencies. See the lemma below desnanot_jacobi_field.


/-- Equivalence that moves indices {0, last} to the first two positions.
    Maps: 0 → inl 0, last → inl 1, k (for 1 ≤ k < last) → inr (k-1) -/
def finCornerPerm (m : ℕ) : Fin (m + 2) ≃ Fin 2 ⊕ Fin m where
  toFun := fun i =>
    if h0 : i = 0 then Sum.inl 0
    else if hlast : i = Fin.last (m + 1) then Sum.inl 1
    else Sum.inr ⟨i.val - 1, by
      have hi : i.val ≠ 0 := by intro heq; apply h0; exact Fin.ext heq
      have hi' : i.val ≠ m + 1 := by intro heq; apply hlast; simp [Fin.last, Fin.ext_iff, heq]
      omega⟩
  invFun := fun x =>
    match x with
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => Fin.last (m + 1)
    | Sum.inl ⟨n+2, h⟩ => absurd h (by omega)
    | Sum.inr k => ⟨k.val + 1, by omega⟩
  left_inv := by
    intro i
    simp only
    split_ifs with h0 hlast
    · simp [h0]
    · simp [hlast]
    · have hi : i.val ≠ 0 := by intro heq; apply h0; exact Fin.ext heq
      have hi' : i.val ≠ m + 1 := by intro heq; apply hlast; simp [Fin.last, Fin.ext_iff, heq]
      simp only [Fin.ext_iff]
      omega
  right_inv := by
    intro x
    match x with
    | Sum.inl ⟨0, _⟩ => simp
    | Sum.inl ⟨1, _⟩ =>
      simp only [Fin.last, Fin.isValue]
      have hne0 : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ 0 := by simp
      simp only [dif_neg hne0]
      simp
    | Sum.inl ⟨n+2, h⟩ => exact absurd h (by omega)
    | Sum.inr k =>
      have hne0 : (⟨k.val + 1, by omega⟩ : Fin (m + 2)) ≠ 0 := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_zero]; omega
      have hnelast : (⟨k.val + 1, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
      simp only [dif_neg hne0, dif_neg hnelast, Sum.inr.injEq]
      ext; simp only [Nat.add_sub_cancel]

end Determinants
end AlgebraicCombinatorics
