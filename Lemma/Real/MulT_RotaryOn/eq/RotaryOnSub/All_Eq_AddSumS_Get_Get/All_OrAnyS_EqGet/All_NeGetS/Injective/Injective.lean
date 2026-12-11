import Lemma.Real.RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective
import Lemma.Real.RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective
import Lemma.Real.RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective
open Matrix Real
open scoped Matrix Real


private lemma sum_mul_ite
  {d : ℕ}
-- given
  (t s : Fin d)
  (f_1 g_1 : ∀ _ : Fin d, ℝ) :
-- imply
  (∑ r : Fin d, (if r = t then f_1 r else 0) * (if r = s then g_1 r else 0)) =
    if t = s then f_1 t * g_1 t else 0 := by
-- proof
  if h : t = s then
    subst h
    have hterm (r : Fin d) :
      (if r = t then f_1 r else 0) * (if r = t then g_1 r else 0) =
        if r = t then f_1 r * g_1 r else 0 := by
      if hr : r = t then
        simp [hr]
      else
        simp [hr]
    simp_rw [hterm]
    simp
  else
    rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro r _
    if hr : r = t then
      simp [hr, h]
    else
      simp [hr]

private lemma trig_uu
-- given
  (a b : ℝ) :
-- imply
  Real.cos a * Real.cos b + Real.sin a * Real.sin b = Real.cos (b - a) := by
-- proof
  rw [Real.cos_sub]
  ring

private lemma trig_uv
-- given
  (a b : ℝ) :
-- imply
  -(Real.cos a * Real.sin b) + Real.sin a * Real.cos b = -Real.sin (b - a) := by
-- proof
  rw [Real.sin_sub]
  ring

private lemma trig_vu
-- given
  (a b : ℝ) :
-- imply
  -(Real.sin a * Real.cos b) + Real.cos a * Real.sin b = Real.sin (b - a) := by
-- proof
  rw [Real.sin_sub]
  ring

private lemma trig_vv
-- given
  (a b : ℝ) :
-- imply
  Real.sin a * Real.sin b + Real.cos a * Real.cos b = Real.cos (b - a) := by
-- proof
  rw [Real.cos_sub]
  ring

/-- Left-transposing a rotation multiplies the angles: `(R α)ᵀ * R β = R (β - α)`. -/
@[path]
private lemma main
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (hsurj : ∀ i : Fin (d + d), (∃ t : Fin d, u[t] = i) ∨ (∃ t : Fin d, v[t] = i))
  (hsum : ∀ f : Fin (d + d) → ℝ,
    ∑ i : Fin (d + d), f[i] = ∑ t : Fin d, f[u[t]] + ∑ t : Fin d, f[v[t]])
  (α β : Fin d → ℝ) :
-- imply
  (α.rotaryOn u v)ᵀ * β.rotaryOn u v = (β - α).rotaryOn u v := by
-- proof
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := hsurj i
  ·
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hsurj j
    ·
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i u[t] * β.rotaryOn u v i u[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] u[t] * β.rotaryOn u v u[r] u[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] u[t] * β.rotaryOn u v v[r] u[s] :=
        hsum (fun k => α.rotaryOn u v k u[t] * β.rotaryOn u v k u[s])
      rw [hsum']
      simp_rw [RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv α,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv β,
        RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv α,
        RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv β,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv (β - α)]
      simp_rw [sum_mul_ite]
      simp only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_uu]
      else
        simp [h]
    ·
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i u[t] * β.rotaryOn u v i v[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] u[t] * β.rotaryOn u v u[r] v[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] u[t] * β.rotaryOn u v v[r] v[s] :=
        hsum (fun k => α.rotaryOn u v k u[t] * β.rotaryOn u v k v[s])
      rw [hsum']
      simp_rw [RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv α,
        RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv β,
        RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv α,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv β,
        RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_uv]
      else
        simp [h]
  ·
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hsurj j
    ·
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i v[t] * β.rotaryOn u v i u[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] v[t] * β.rotaryOn u v u[r] u[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] v[t] * β.rotaryOn u v v[r] u[s] :=
        hsum (fun k => α.rotaryOn u v k v[t] * β.rotaryOn u v k u[s])
      rw [hsum']
      simp_rw [RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv α,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective h_u huv β,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv α,
        RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv β,
        RotaryOn.eq.Ite_SinGet.All_NeGetS.Injective.Injective h_u h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_vu]
      else
        simp [h]
    ·
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i v[t] * β.rotaryOn u v i v[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] v[t] * β.rotaryOn u v u[r] v[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] v[t] * β.rotaryOn u v v[r] v[s] :=
        hsum (fun k => α.rotaryOn u v k v[t] * β.rotaryOn u v k v[s])
      rw [hsum']
      simp_rw [RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv α,
        RotaryOn.eq.Ite_NegSinGet.All_NeGetS.Injective.Injective h_u h_v huv β,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv α,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv β,
        RotaryOn.eq.Ite_CosGet.All_NeGetS.Injective.vv h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_vv]
      else
        simp [h]


-- created on 2026-11-23
-- updated on 2026-12-11
