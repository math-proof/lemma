import Lemma.Matrix.EqRotaryOn__01.of.All_Any_In_Brace.All_Ne.Injective.Injective
import Lemma.Real.MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective
import Mathlib
open Fin Matrix Real
open scoped Matrix Real


/-- A rotation is invertible with inverse its transpose. -/
@[path]
private lemma main
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (hsurj : ∀ i : Fin (d + d), ∃ t : Fin d, i ∈ ({u[t], v[t]} : Set (Fin (d + d))))
  (hsum : ∀ f : Fin (d + d) → ℝ, ∑ i : Fin (d + d), f[i] = ∑ t : Fin d, f[u[t]] + ∑ t : Fin d, f[v[t]])
  (φ : Fin d → ℝ) :
-- imply
  (φ.rotaryOn u v)⁻¹ = (φ.rotaryOn u v)ᵀ := by
-- proof
  apply Matrix.inv_eq_left_inv
  have hdisj : ∀ i : Fin (d + d), (∃ t : Fin d, u[t] = i) ∨ (∃ t : Fin d, v[t] = i) := by
    intro i
    obtain ⟨t, ht⟩ := hsurj i
    obtain h | h := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    · exact Or.inl ⟨t, h.symm⟩
    · exact Or.inr ⟨t, h.symm⟩
  have hmul :=
    MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective
      h_u h_v huv hdisj hsum φ φ
  have hsub : (φ - φ) = 0 := by
    funext t
    simp
  rw [hmul, hsub,
    EqRotaryOn__01.of.All_Any_In_Brace.All_Ne.Injective.Injective h_u h_v huv hsurj]


-- created on 2026-11-23
-- updated on 2026-12-11
