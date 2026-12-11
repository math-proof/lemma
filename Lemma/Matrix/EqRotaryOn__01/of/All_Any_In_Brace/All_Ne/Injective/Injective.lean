import Lemma.Real.RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective
import Lemma.Real.RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective
import Lemma.Real.RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective
open Matrix Real


/-- The zero-angle rotation is the identity. -/
@[path]
private lemma main
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (hsurj : ∀ i : Fin (d + d), ∃ t : Fin d, i ∈ ({u[t], v[t]} : Set (Fin (d + d)))) :
-- imply
  (0 : Fin d → ℝ).rotaryOn u v = 1 := by
-- proof
  ext i j
  obtain ⟨t, ht⟩ := hsurj i
  obtain ⟨s, hs⟩ := hsurj j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hs
  obtain rfl | rfl := ht <;> obtain rfl | rfl := hs
  ·
    have hrot := RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.cos_zero]
    if h : t = s then
      simp [h]
    else
      simp [h]
      exact fun he => h (h_u he)
  ·
    have hrot := RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.sin_zero]
    simp
    exact huv t s
  ·
    have hrot := RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.sin_zero]
    have hne : v[t] ≠ u[s] := (huv s t).symm
    simp
    exact (huv s t).symm
  ·
    have hrot := RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.cos_zero]
    if h : t = s then
      simp [h]
    else
      simp [h]
      exact fun he => h (h_v he)


-- created on 2026-11-23
-- updated on 2026-12-11
