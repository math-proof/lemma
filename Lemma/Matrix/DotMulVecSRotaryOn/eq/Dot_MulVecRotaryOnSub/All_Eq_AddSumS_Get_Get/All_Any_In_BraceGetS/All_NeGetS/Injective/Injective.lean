import Initialize.Tactic.Attr.Basic
import Lemma.Real.MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective
import Mathlib
open Matrix Real
open scoped Matrix Real


/--
Rotations on the same planes collapse to the relative angle under the dot product:
\((R_\alpha q) \cdot (R_\beta k) = q \cdot (R_{\beta - \alpha} k)\).
-/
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
  (α β : Fin d → ℝ)
  (q k : Fin (d + d) → ℝ) :
-- imply
  α.rotaryOn u v *ᵥ q ⬝ᵥ β.rotaryOn u v *ᵥ k =
    q ⬝ᵥ (β - α).rotaryOn u v *ᵥ k := by
-- proof
  have hdisj : ∀ i : Fin (d + d), (∃ t : Fin d, u[t] = i) ∨ (∃ t : Fin d, v[t] = i) := by
    intro i
    obtain ⟨t, ht⟩ := hsurj i
    obtain h | h := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    · exact Or.inl ⟨t, h.symm⟩
    · exact Or.inr ⟨t, h.symm⟩
  have hmul := MulT_RotaryOn.eq.RotaryOnSub.All_Eq_AddSumS_Get_Get.All_OrAnyS_EqGet.All_NeGetS.Injective.Injective h_u h_v huv hdisj hsum α β
  rw [← hmul, ← Matrix.mulVec_mulVec, dotProduct_comm]
  exact (Matrix.dotProduct_transpose_mulVec (α.rotaryOn u v) q
    (β.rotaryOn u v *ᵥ k)).symm


-- created on 2026-11-27
-- updated on 2026-12-11
