import Mathlib
import Initialize.Tactic.Attr.Basic

open groupCohomology

/--
[groupCohomology_isCoboundary1_of_addEquiv_pi](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_groupCohomology_isCoboundary1_of_addEquiv_pi.lean)
-/
@[path]
private lemma main
  {G P P₀ : Type*} [Group G] [AddCommGroup P] [AddCommGroup P₀] [SMul G P]
  {f : G → P}
-- given
  (e : P ≃+ (G → P₀))
  (h₀ : ∀ (h : G) (p : P) (x : G), e (h • p) x = e p (h⁻¹ * x))
  (h₁ : IsCocycle₁ f) :
-- imply
  IsCoboundary₁ f := by
-- proof
  refine ⟨e.symm (fun x => e (f x⁻¹) 1), fun g => ?_⟩
  apply e.injective
  funext x
  rw [map_sub, e.apply_symm_apply, Pi.sub_apply, h₀, e.apply_symm_apply, mul_inv_rev, inv_inv]

  rw [h₁ x⁻¹ g, map_add, Pi.add_apply, h₀, inv_inv, mul_one, add_sub_cancel_right]


-- created on 2026-10-05
-- updated on 2026-12-31
