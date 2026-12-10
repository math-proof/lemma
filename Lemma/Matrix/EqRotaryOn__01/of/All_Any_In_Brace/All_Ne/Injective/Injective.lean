import Def.FunctionFin_Real.Matrix_Fin_Real
import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Mathlib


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
    have hrot := rotaryOn_uu h_u huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.cos_zero]
    if h : t = s then
      simp [h]
    else
      simp [h]
      exact fun he => h (h_u he)
  ·
    have hrot := rotaryOn_uv h_u h_v huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.sin_zero]
    simp
    exact huv t s
  ·
    have hrot := rotaryOn_vu h_u h_v huv (0 : Fin d → ℝ) t s
    simp only [GetElem.fin, Pi.zero_apply] at hrot
    simp only [GetElem.fin] at huv ⊢
    rw [hrot, Matrix.one_apply, Real.sin_zero]
    have hne : v[t] ≠ u[s] := (huv s t).symm
    simp
    exact (huv s t).symm
  ·
    have hrot := rotaryOn_vv h_v huv (0 : Fin d → ℝ) t s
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
