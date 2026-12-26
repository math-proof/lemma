/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section12.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Colimits
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section12

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Limits

namespace BarycentricSubdivision

/-- The identity map `Δ^n → Δ^n` viewed as a singular `n`-simplex of `Δ^n`. This is
the universal `n`-simplex `ι_n` on which the subdivision construction is built. -/
def identitySimplex (n : ℕ) : SingType (stdSimplexTop n) n :=
  ULift.up (𝟙 (stdSimplexTop n))

/-- The set-level cone construction `b * τ` taking a `(k+1)`-simplex of `Δ^n`. Given
a cone point `b ∈ Δ^n` and a `k`-simplex `τ : Δ^k → Δ^n`, this sends a point
`x = (t₀, t₁, …, t_{k+1})` of `Δ^{k+1}` to the linear interpolation
`t₀ · b + (1 - t₀) · τ(x₁, …, x_{k+1})` after renormalizing the tail. -/
def coneSingularSimplexFun {n k : ℕ} (b : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (τ : stdSimplexTop k ⟶ stdSimplexTop n)
    (x : ↑(stdSimplexTop (k + 1))) : ↑(stdSimplexTop n) := by
  have hnn : ∀ i : Fin (k + 2), (0 : ℝ) ≤ x.down.weights i :=
    fun i => x.down.weights_nonneg i
  have hsum : ∑ i : Fin (k + 2), x.down.weights i = 1 := by
    simpa using x.down.total_of_fintype
  let t₀ := x.down.weights 0
  have ht₀_le : t₀ ≤ 1 := by
    have h1 : t₀ ≤ ∑ i, x.down.weights i :=
      Finset.single_le_sum (f := fun i => x.down.weights i) (fun i _ => hnn i)
        (Finset.mem_univ (0 : Fin (k + 2)))
    linarith [hsum]
  exact if h : t₀ = 1 then ULift.up b
  else
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le h
    let s := 1 - t₀
    have hs : (0 : ℝ) < s := sub_pos.mpr ht₀_lt
    let normTail : Convexity.StdSimplex ℝ (Fin (k + 1)) :=
      ⟨Finsupp.equivFunOnFinite.symm (fun i => x.down.weights (Fin.succ i) / s), by
        intro i
        simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply]
        exact div_nonneg (hnn _) (le_of_lt hs), by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp only [Finsupp.coe_equivFunOnFinite_symm]
        have htail : ∑ i : Fin (k + 1), x.down.weights (Fin.succ i) = s := by
          have heq : ∑ i, x.down.weights i =
              x.down.weights 0 + ∑ i : Fin (k + 1), x.down.weights (Fin.succ i) :=
            Fin.sum_univ_succ x.down.weights
          linarith [hsum]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, htail, mul_inv_cancel₀ (ne_of_gt hs)]⟩
    let τ_applied := (τ.hom' (ULift.up normTail)).down
    ULift.up ⟨Finsupp.equivFunOnFinite.symm
        (fun j => t₀ * b.weights j + s * τ_applied.weights j), by
      intro j
      simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero, Pi.zero_apply]
      apply add_nonneg
      · exact mul_nonneg (hnn 0) (b.weights_nonneg j)
      · exact mul_nonneg (le_of_lt hs) (τ_applied.weights_nonneg j), by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [b.total_of_fintype, τ_applied.total_of_fintype]
      linarith⟩

/-- The cone map `coneSingularSimplexFun b τ : Δ^{k+1} → Δ^n` is continuous. -/
def chainGenerator {X : TopCat.{0}} {n : ℕ} (σ : SingType X n) :
    ↑((singularChainFunctorZ.obj X).X n) :=
  (Sigma.ι (fun (_ : SingType X n) => AddCommGrpCat.of ℤ) σ) (1 : ℤ)

/-- Push forward a chain `elem ∈ S_k(Δ^k)` along a singular `k`-simplex `σ : Δ^k → X`
to obtain a chain in `S_k(X)`. -/
def chainPushforward {X : TopCat.{0}} {k : ℕ}
    (elem : ↑((singularChainFunctorZ.obj (stdSimplexTop k)).X k))
    (σ : SingType X k) :
    ↑((singularChainFunctorZ.obj X).X k) :=
  ((singularChainFunctorZ.map σ.down).f k) elem

/-- Endomorphism of `S_k(X)` built from a chosen element `elem ∈ S_k(Δ^k)`: on each
generator `σ` it returns the pushforward `σ_*(elem)`. This is the abstract pattern
used to define the subdivision operator from its values on the universal simplex. -/
def sdDegreeWithElem {k : ℕ}
    (elem : ↑((singularChainFunctorZ.obj (stdSimplexTop k)).X k))
    (X : TopCat.{0}) :
    (singularChainFunctorZ.obj X).X k ⟶ (singularChainFunctorZ.obj X).X k := by
  rw [chainGroup_eq_coprod]
  exact Sigma.desc (fun σ =>
    AddCommGrpCat.ofHom ((zmultiplesHom _) (chainPushforward elem σ)))

/-- The subdivision `$ι_n ∈ S_n(Δ^n)` of the universal `n`-simplex, defined recursively:
in degree `0` it is the identity simplex, and in degree `n + 1` it is the cone
from the barycenter over the subdivision of the boundary `d ι_{n+1}`. This is the
inductive definition driving the construction of the subdivision operator
of Proposition 12.1. -/
def homotopyPushforward {X : TopCat.{0}} {k : ℕ}
    (elem : ↑((singularChainFunctorZ.obj (stdSimplexTop k)).X (k + 1)))
    (σ : SingType X k) :
    ↑((singularChainFunctorZ.obj X).X (k + 1)) :=
  ((singularChainFunctorZ.map σ.down).f (k + 1)) elem

/-- Degree-raising map `S_k(X) → S_{k+1}(X)` built from a chosen element
`elem ∈ S_{k+1}(Δ^k)`: on each generator `σ` it returns `σ_*(elem)`. This is the
abstract pattern used to build the chain homotopy. -/
def homotopyDegreeWithElem {k : ℕ}
    (elem : ↑((singularChainFunctorZ.obj (stdSimplexTop k)).X (k + 1)))
    (X : TopCat.{0}) :
    (singularChainFunctorZ.obj X).X k ⟶ (singularChainFunctorZ.obj X).X (k + 1) := by
  rw [chainGroup_eq_coprod]
  exact Sigma.desc (fun σ =>
    AddCommGrpCat.ofHom ((zmultiplesHom _) (homotopyPushforward elem σ)))

end BarycentricSubdivision
end
