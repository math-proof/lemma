import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite

/--
[AlgebraicGeometry_Scheme_Hom_eq_of_fromSpecStalk_genericPoint_comp_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_Scheme_Hom_eq_of_fromSpecStalk_genericPoint_comp_eq.lean)
-/
@[path]
private lemma main
  {U H S : Scheme.{u}} [IsIntegral U]
  {h₀ : U ⟶ S}
  {h₁ : H ⟶ S} [IsSeparated h₁]
  {f g : U ⟶ H}
-- given
  (h₂ : f ≫ h₁ = h₀)
  (h₃ : g ≫ h₁ = h₀)
  (h : U.fromSpecStalk (genericPoint U) ≫ f = U.fromSpecStalk (genericPoint U) ≫ g) :
-- imply
  f = g := by
-- proof
  have : IsDominant (U.fromSpecStalk (genericPoint U)) := by
    constructor
    have hmem : genericPoint U ∈ Set.range (U.fromSpecStalk (genericPoint U)).base :=
      ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩
    have hd : Dense ({genericPoint U} : Set U) := by
      rw [dense_iff_closure_eq]
      exact genericPoint_closure U
    exact hd.mono (Set.singleton_subset_iff.mpr hmem)
  exact ext_of_isDominant_of_isSeparated h₁ (h₂.trans h₃.symm) (U.fromSpecStalk (genericPoint U)) h


-- created on 2026-10-05
-- updated on 2027-01-01
