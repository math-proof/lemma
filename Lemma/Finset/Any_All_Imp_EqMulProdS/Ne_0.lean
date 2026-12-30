import Mathlib
import Initialize.Tactic.Attr.Basic
open NumberField IsDedekindDomain


/--
[NumberField_exists_finset_forall_prod_infinitePlace_pow_mul_prod_norm_algebraMap_adicCompletion_eq_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_NumberField_exists_finset_forall_prod_infinitePlace_pow_mul_prod_norm_algebraMap_adicCompletion_eq_one.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {x : K}
-- given
  (h₀ : x ≠ 0) :
-- imply
  ∃ T₀ : Finset (HeightOneSpectrum (𝓞 K)), ∀ T : Finset (HeightOneSpectrum (𝓞 K)), T₀ ⊆ T →
      ((∏ v : InfinitePlace K, v x ^ v.mult) * ∏ v ∈ T, ‖algebraMap K (v.adicCompletion K) x‖) = 1 := by
-- proof
  classical
  have h₁ : (Function.mulSupport fun w : FinitePlace K => w x).Finite :=
    FinitePlace.hasFiniteMulSupport h₀
  refine ⟨h₁.toFinset.image FinitePlace.maximalIdeal, fun T hT => ?_⟩
  have h₂ : ∏ v ∈ T, ‖algebraMap K (v.adicCompletion K) x‖ = ∏ᶠ w : FinitePlace K, w x := by
    rw [finprod_eq_prod_of_mulSupport_subset (fun w : FinitePlace K => w x)
      (s := T.image FinitePlace.mk) _]
    ·
      rw [Finset.prod_image (fun a _ b _ h => FinitePlace.mk_eq_iff.mp h)]
      rfl
    ·
      intro w hw
      rw [Finset.coe_image]
      exact ⟨w.maximalIdeal, hT (Finset.mem_image_of_mem _ (h₁.mem_toFinset.mpr hw)),
        FinitePlace.mk_maximalIdeal w⟩
  rw [h₂]
  exact NumberField.prod_abs_eq_one h₀


-- created on 2026-10-05
-- updated on 2026-12-30
