import Def.FunctionFin_Real.Matrix_Fin_Real
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Mathlib
open scoped Matrix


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

private lemma rotaryOn_uu
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (θ : Fin d → ℝ)
  (t s : Fin d) :
-- imply
  θ.rotaryOn u v u[t] u[s] = if t = s then θ[t].cos else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : u[t] ≠ u[r] := fun h => hne (h_u h).symm
    have htv : u[t] ≠ v[r] := huv t r
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htv : u[t] ≠ v[t] := huv t t
    have hsw : u[s] ≠ v[t] := huv s t
    simp only [GetElem.fin] at htv hsw
    if hts : t = s then
      subst hts
      simp [htv]
    else
      have hsu : u[s] ≠ u[t] := fun h => hts (h_u h).symm
      simp only [GetElem.fin] at hsu
      simp [hts, htv, hsw, hsu]

private lemma rotaryOn_uv
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (θ : Fin d → ℝ)
  (t s : Fin d) :
-- imply
  θ.rotaryOn u v u[t] v[s] = if t = s then -θ[t].sin else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : u[t] ≠ u[r] := fun h => hne (h_u h).symm
    have htv : u[t] ≠ v[r] := huv t r
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htu : u[t] ≠ v[t] := huv t t
    have hcol : v[s] ≠ u[t] := (huv t s).symm
    simp only [GetElem.fin] at htu hcol
    if hts : t = s then
      subst hts
      simp [htu, hcol]
    else
      have hsv : v[s] ≠ v[t] := fun h => hts (h_v h).symm
      simp only [GetElem.fin] at hsv
      simp [hts, htu, hcol, hsv]

private lemma rotaryOn_vu
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_u : u.Injective)
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (θ : Fin d → ℝ)
  (t s : Fin d) :
-- imply
  θ.rotaryOn u v v[t] u[s] = if t = s then θ[t].sin else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : v[t] ≠ u[r] := (huv r t).symm
    have htv : v[t] ≠ v[r] := fun h => hne (h_v h).symm
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htu : v[t] ≠ u[t] := (huv t t).symm
    have hcol : u[s] ≠ v[t] := huv s t
    simp only [GetElem.fin] at htu hcol
    if hts : t = s then
      subst hts
      simp [htu, hcol]
    else
      have hsu : u[s] ≠ u[t] := fun h => hts (h_u h).symm
      simp only [GetElem.fin] at hsu
      simp [hts, htu, hcol, hsu]

private lemma rotaryOn_vv
  {d : ℕ}
  {u v : Fin d → Fin (d + d)}
-- given
  (h_v : v.Injective)
  (huv : ∀ t s : Fin d, u[t] ≠ v[s])
  (θ : Fin d → ℝ)
  (t s : Fin d) :
-- imply
  θ.rotaryOn u v v[t] v[s] = if t = s then θ[t].cos else 0 := by
-- proof
  unfold Function.rotaryOn
  rw [Matrix.of_apply]
  simp only [GetElem.fin]
  refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
  ·
    intro r _ hne
    have htu : v[t] ≠ u[r] := (huv r t).symm
    have htv : v[t] ≠ v[r] := fun h => hne (h_v h).symm
    simp only [GetElem.fin] at htu htv
    simp [htu, htv]
  ·
    intro h
    exact absurd (Finset.mem_univ t) h
  ·
    have htu : v[t] ≠ u[t] := (huv t t).symm
    have hcol : v[s] ≠ u[t] := (huv t s).symm
    simp only [GetElem.fin] at htu hcol
    if hts : t = s then
      subst hts
      simp [htu]
    else
      have hsv : v[s] ≠ v[t] := fun h => hts (h_v h).symm
      simp only [GetElem.fin] at hsv
      simp [hts, htu, hcol, hsv]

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
  cases (hsurj i) with
  | inl hi =>
    obtain ⟨t, rfl⟩ := hi
    cases hsurj j with
    | inl hj =>
      obtain ⟨s, rfl⟩ := hj
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i u[t] * β.rotaryOn u v i u[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] u[t] * β.rotaryOn u v u[r] u[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] u[t] * β.rotaryOn u v v[r] u[s] :=
        hsum (fun k => α.rotaryOn u v k u[t] * β.rotaryOn u v k u[s])
      rw [hsum']
      simp_rw [rotaryOn_uu h_u huv α, rotaryOn_uu h_u huv β, rotaryOn_vu h_u h_v huv α,
        rotaryOn_vu h_u h_v huv β, rotaryOn_uu h_u huv (β - α)]
      simp_rw [sum_mul_ite]
      simp (config := { failIfUnchanged := false }) only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_uu]
      else
        simp [h]
    | inr hj =>
      obtain ⟨s, rfl⟩ := hj
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i u[t] * β.rotaryOn u v i v[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] u[t] * β.rotaryOn u v u[r] v[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] u[t] * β.rotaryOn u v v[r] v[s] :=
        hsum (fun k => α.rotaryOn u v k u[t] * β.rotaryOn u v k v[s])
      rw [hsum']
      simp_rw [rotaryOn_uu h_u huv α, rotaryOn_uv h_u h_v huv β, rotaryOn_vu h_u h_v huv α,
        rotaryOn_vv h_v huv β, rotaryOn_uv h_u h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp (config := { failIfUnchanged := false }) only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_uv]
      else
        simp [h]
  | inr hi =>
    obtain ⟨t, rfl⟩ := hi
    cases hsurj j with
    | inl hj =>
      obtain ⟨s, rfl⟩ := hj
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i v[t] * β.rotaryOn u v i u[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] v[t] * β.rotaryOn u v u[r] u[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] v[t] * β.rotaryOn u v v[r] u[s] :=
        hsum (fun k => α.rotaryOn u v k v[t] * β.rotaryOn u v k u[s])
      rw [hsum']
      simp_rw [rotaryOn_uv h_u h_v huv α, rotaryOn_uu h_u huv β, rotaryOn_vv h_v huv α,
        rotaryOn_vu h_u h_v huv β, rotaryOn_vu h_u h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp (config := { failIfUnchanged := false }) only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_vu]
      else
        simp [h]
    | inr hj =>
      obtain ⟨s, rfl⟩ := hj
      have hsum' :
        ∑ i : Fin (d + d), α.rotaryOn u v i v[t] * β.rotaryOn u v i v[s] =
          ∑ r : Fin d, α.rotaryOn u v u[r] v[t] * β.rotaryOn u v u[r] v[s] +
          ∑ r : Fin d, α.rotaryOn u v v[r] v[t] * β.rotaryOn u v v[r] v[s] :=
        hsum (fun k => α.rotaryOn u v k v[t] * β.rotaryOn u v k v[s])
      rw [hsum']
      simp_rw [rotaryOn_uv h_u h_v huv α, rotaryOn_uv h_u h_v huv β, rotaryOn_vv h_v huv α,
        rotaryOn_vv h_v huv β, rotaryOn_vv h_v huv (β - α)]
      simp_rw [sum_mul_ite]
      simp (config := { failIfUnchanged := false }) only [GetElem.fin, Pi.sub_apply]
      if h : t = s then
        simp [h, trig_vv]
      else
        simp [h]


-- created on 2026-11-23
-- updated on 2026-12-11
