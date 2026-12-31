import Mathlib
import Initialize.Tactic.Attr.Basic

open scoped TensorProduct

/--
[FullLevelTate_exists_linearEquiv_cancelBaseChange_of_algebraMap_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FullLevelTate_exists_linearEquiv_cancelBaseChange_of_algebraMap_eq.lean)
-/
@[path]
private lemma main
  [CommRing O'] [CommRing K] [Algebra O' K] [AddCommMonoid T]
  {h₀ : ℕ} [Fact h₀.Prime] [Algebra ℤ_[h₀] O'] [Algebra ℚ_[h₀] K] [Module ℤ_[h₀] T]
-- given
  (h₁ : ∀ z : ℤ_[h₀], algebraMap O' K (algebraMap ℤ_[h₀] O' z) = algebraMap ℚ_[h₀] K (z : ℚ_[h₀])) :
-- imply
  ∃ e : K ⊗[O'] (O' ⊗[ℤ_[h₀]] T) ≃ₗ[K] K ⊗[ℚ_[h₀]] (ℚ_[h₀] ⊗[ℤ_[h₀]] T),
      ∀ (c : K) (a : O') (x : T),
        e (c ⊗ₜ[O'] (a ⊗ₜ[ℤ_[h₀]] x)) = (algebraMap O' K a * c) ⊗ₜ[ℚ_[h₀]] ((1 : ℚ_[h₀]) ⊗ₜ[ℤ_[h₀]] x) := by
-- proof
  classical
  let : Algebra ℤ_[h₀] K := ((algebraMap O' K).comp (algebraMap ℤ_[h₀] O')).toAlgebra
  have hT1 : IsScalarTower ℤ_[h₀] O' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hT2 : IsScalarTower ℤ_[h₀] ℚ_[h₀] K := by
    refine IsScalarTower.of_algebraMap_eq (fun z => ?_)
    show algebraMap O' K (algebraMap ℤ_[h₀] O' z) = _
    rw [h₁ z]
    rfl
  let e₁ : K ⊗[O'] (O' ⊗[ℤ_[h₀]] T) ≃ₗ[K] K ⊗[ℤ_[h₀]] T :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[h₀] O' K K T
  let e₂ : K ⊗[ℚ_[h₀]] (ℚ_[h₀] ⊗[ℤ_[h₀]] T) ≃ₗ[K] K ⊗[ℤ_[h₀]] T :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ_[h₀] ℚ_[h₀] K K T
  refine ⟨e₁.trans e₂.symm, fun c a x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  simp only [e₁, e₂, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, map_one,
    one_mul]


-- created on 2026-10-05
-- updated on 2026-12-31
