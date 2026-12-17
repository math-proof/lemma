import Initialize.Tactic.Attr.Basic
open Polynomial


private lemma injective_rpow_neg {N : ℕ}
-- given
  (h : N > 1) :
-- imply
  Function.Injective fun t : ℝ => (N : ℂ) ^ (-(t : ℂ)) := by
-- proof
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast h
  intro t₁ t₂ ht
  have e1 : ∀ t : ℝ, (N : ℂ) ^ (-(t : ℂ)) = (((N : ℝ) ^ (-t) : ℝ) : ℂ) := by
    intro t
    rw [Complex.ofReal_cpow (by positivity : (0:ℝ) ≤ (N : ℝ))]
    push_cast
    rfl
  simp only [e1] at ht
  have ht2 : (N : ℝ) ^ (-t₁) = (N : ℝ) ^ (-t₂) := by exact_mod_cast ht
  have hmono : StrictMono fun t : ℝ => (N : ℝ) ^ t := fun a b hab => (Real.rpow_lt_rpow_left_iff hN1).2 hab
  have := hmono.injective ht2
  linarith

private lemma poly_form_eq {N : ℕ} {S : Set ℝ} {f : ℝ → ℂ}
  {P Q P' Q' : ℂ[X]} {m m' : ℤ}
-- given
  (h₀ : N > 1) (h₁ : S.Infinite)
  (h : ∀ t : ℝ, t ∈ S → f t * Q.eval ((N : ℂ) ^ (-(t : ℂ))) = (N : ℂ) ^ ((m : ℂ) * (t : ℂ)) * P.eval ((N : ℂ) ^ (-(t : ℂ))))
  (h' : ∀ t : ℝ, t ∈ S → f t * Q'.eval ((N : ℂ) ^ (-(t : ℂ))) = (N : ℂ) ^ ((m' : ℂ) * (t : ℂ)) * P'.eval ((N : ℂ) ^ (-(t : ℂ)))) :
-- imply
  Polynomial.X ^ (m' - m).toNat * (P * Q') = Polynomial.X ^ (m - m').toNat * (P' * Q) := by
-- proof
  classical
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  set e : ℕ := (m' - m).toNat with he
  set e' : ℕ := (m - m').toNat with he'
  set M : ℤ := max m m' with hM
  have hMe : (M : ℤ) - m = e := by
    simp only [he, hM]; obtain hle | hle := le_total m m'
    · rw [max_eq_right hle, Int.toNat_of_nonneg (sub_nonneg.2 hle)]
    ·
      rw [max_eq_left hle, sub_self, Int.toNat_of_nonpos (sub_nonpos.2 hle)]; simp
  have hMe' : (M : ℤ) - m' = e' := by
    simp only [he', hM]; obtain hle | hle := le_total m m'
    ·
      rw [max_eq_right hle, sub_self, Int.toNat_of_nonpos (sub_nonpos.2 hle)]; simp
    · rw [max_eq_left hle, Int.toNat_of_nonneg (sub_nonneg.2 hle)]
  have hx : ∀ (k : ℤ) (n : ℕ) (t : ℝ), (M : ℤ) - k = n →
      (N : ℂ) ^ ((k : ℂ) * (t : ℂ)) * (N : ℂ) ^ (-((M : ℂ) * (t : ℂ))) = ((N : ℂ) ^ (-(t : ℂ))) ^ n := by
    intro k n t hk
    rw [← Complex.cpow_add _ _ hN0, ← Complex.cpow_nat_mul]
    congr 1
    have : (n : ℂ) = (M : ℂ) - (k : ℂ) := by exact_mod_cast hk.symm
    rw [this]; ring
  have hA : ∀ t : ℝ, t ∈ S →
      (Polynomial.X ^ e * (P * Q')).eval ((N : ℂ) ^ (-(t : ℂ))) =
        (Polynomial.X ^ e' * (P' * Q)).eval ((N : ℂ) ^ (-(t : ℂ))) := by
    intro t ht
    have h₁ := h t ht
    have h₂ := h' t ht
    have key : (N : ℂ) ^ ((m : ℂ) * (t : ℂ)) * P.eval ((N : ℂ) ^ (-(t : ℂ))) * Q'.eval ((N : ℂ) ^ (-(t : ℂ))) =
        (N : ℂ) ^ ((m' : ℂ) * (t : ℂ)) * P'.eval ((N : ℂ) ^ (-(t : ℂ))) * Q.eval ((N : ℂ) ^ (-(t : ℂ))) := calc
      _ = (f t * Q.eval ((N : ℂ) ^ (-(t : ℂ)))) * Q'.eval ((N : ℂ) ^ (-(t : ℂ))) := by rw [h₁]
        _ = (f t * Q'.eval ((N : ℂ) ^ (-(t : ℂ)))) * Q.eval ((N : ℂ) ^ (-(t : ℂ))) := by ring
        _ = (N : ℂ) ^ ((m' : ℂ) * (t : ℂ)) * P'.eval ((N : ℂ) ^ (-(t : ℂ))) * Q.eval ((N : ℂ) ^ (-(t : ℂ))) := by rw [h₂]
    have key2 := congrArg (fun z => z * (N : ℂ) ^ (-((M : ℂ) * (t : ℂ)))) key
    have l1 := hx m e t hMe
    have l2 := hx m' e' t hMe'
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    calc
      _ = ((N : ℂ) ^ ((m : ℂ) * (t : ℂ)) * P.eval ((N : ℂ) ^ (-(t : ℂ))) * Q'.eval ((N : ℂ) ^ (-(t : ℂ)))) * (N : ℂ) ^ (-((M : ℂ) * (t : ℂ))) := by
        rw [← l1]; ring
      _ = ((N : ℂ) ^ ((m' : ℂ) * (t : ℂ)) * P'.eval ((N : ℂ) ^ (-(t : ℂ))) * Q.eval ((N : ℂ) ^ (-(t : ℂ)))) * (N : ℂ) ^ (-((M : ℂ) * (t : ℂ))) :=
        key2
      _ = ((N : ℂ) ^ (-(t : ℂ))) ^ e' * (P'.eval ((N : ℂ) ^ (-(t : ℂ))) * Q.eval ((N : ℂ) ^ (-(t : ℂ)))) := by rw [← l2]; ring
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono (s := (fun t : ℝ => (N : ℂ) ^ (-(t : ℂ))) '' S) ?_ ?_
  ·
    rintro x ⟨t, ht, rfl⟩; exact hA t ht
  · exact h₁.image (injective_rpow_neg (N := N) h₀).injOn

private lemma eval_identity {N i j : ℕ} {a b : ℤ} {A B : ℂ[X]} {s : ℂ}
-- given
  (h₀ : N > 1) (h₁ : (i : ℤ) + a = (j : ℤ) + b)
  (h : Polynomial.X ^ i * A = Polynomial.X ^ j * B) :
-- imply
  A.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((a : ℂ) * s) = B.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((b : ℂ) * s) := by
-- proof
  have := h₀
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hev := congrArg (Polynomial.eval ((N : ℂ) ^ (-s))) h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hev
  have hi : ((N : ℂ) ^ (-s)) ^ i * (N : ℂ) ^ (((i : ℤ) + a : ℂ) * s) = (N : ℂ) ^ ((a : ℂ) * s) := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hN0]; congr 1; push_cast; ring
  have hj : ((N : ℂ) ^ (-s)) ^ j * (N : ℂ) ^ (((j : ℤ) + b : ℂ) * s) = (N : ℂ) ^ ((b : ℂ) * s) := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hN0]; congr 1; push_cast; ring
  have hc : (((i : ℤ) + a : ℂ)) = (((j : ℤ) + b : ℂ)) := by exact_mod_cast h₁
  calc
    _ = A.eval ((N : ℂ) ^ (-s)) * (((N : ℂ) ^ (-s)) ^ i * (N : ℂ) ^ (((i : ℤ) + a : ℂ) * s)) := by rw [hi]
    _ = (((N : ℂ) ^ (-s)) ^ i * A.eval ((N : ℂ) ^ (-s))) * (N : ℂ) ^ (((i : ℤ) + a : ℂ) * s) := by ring
    _ = (((N : ℂ) ^ (-s)) ^ j * B.eval ((N : ℂ) ^ (-s))) * (N : ℂ) ^ (((j : ℤ) + b : ℂ) * s) := by rw [hev, hc]
    _ = B.eval ((N : ℂ) ^ (-s)) * (((N : ℂ) ^ (-s)) ^ j * (N : ℂ) ^ (((j : ℤ) + b : ℂ) * s)) := by ring
    _ = B.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((b : ℂ) * s) := by rw [hj]

private lemma toNat_sub_toNat
-- given
  (k l : ℤ) :
-- imply
  (((k - l).toNat : ℤ)) - (((l - k).toNat : ℤ)) = k - l := by
-- proof
  rw [show l - k = -(k - l) by ring]; exact Int.toNat_sub_toNat_neg (k - l)

private lemma gamma_unique {N : ℕ} {Z Z₀ : ℂ → ℂ} {E : ℂ} {e m m₀ m' m₁ a : ℤ}
  {P P₀ P' Q' P₁ Q₁ Γ₁ Γ₂ : ℂ[X]} {σ₀ σ₁ σ₀' σ₁' : ℝ}
-- given
  (h₀ : N > 1)
  (h₁ : ∀ s : ℂ, σ₀ < s.re → Z s = (N : ℂ) ^ ((m : ℂ) * s) * P.eval ((N : ℂ) ^ (-s)))
  (h₂ : ∀ s : ℂ, s.re < σ₁ → Z₀ s = (N : ℂ) ^ ((m₀ : ℂ) * s) * P₀.eval ((N : ℂ) ^ (-s)))
  (h₃ : ∀ s : ℂ, (N : ℂ) ^ ((m₀ : ℂ) * s) * P₀.eval ((N : ℂ) ^ (-s)) =
    (E * (N : ℂ) ^ ((e : ℂ) * s)) * ((N : ℂ) ^ ((m : ℂ) * s) * P.eval ((N : ℂ) ^ (-s))))
  (h₄ : Q' ≠ 0) (h₅ : Q₁ ≠ 0)
  (h₆ : ∀ s : ℂ, σ₀' < s.re → Z s * Q'.eval ((N : ℂ) ^ (-s)) = (N : ℂ) ^ ((m' : ℂ) * s) * P'.eval ((N : ℂ) ^ (-s)))
  (h₇ : ∀ s : ℂ, s.re < σ₁' → Z₀ s * Q₁.eval ((N : ℂ) ^ (-s)) = (N : ℂ) ^ ((m₁ : ℂ) * s) * P₁.eval ((N : ℂ) ^ (-s)))
  (h₈ : ∀ s : ℂ, Γ₂.eval ((N : ℂ) ^ (-s)) * ((N : ℂ) ^ ((m₁ : ℂ) * s) * P₁.eval ((N : ℂ) ^ (-s))) * Q'.eval ((N : ℂ) ^ (-s)) =
    Γ₁.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((a : ℂ) * s) * ((N : ℂ) ^ ((m' : ℂ) * s) * P'.eval ((N : ℂ) ^ (-s))) * Q₁.eval ((N : ℂ) ^ (-s)))
  (h₉ : P ≠ 0) :
-- imply
  ∀ s : ℂ, Γ₁.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((a : ℂ) * s) = E * (N : ℂ) ^ ((e : ℂ) * s) * Γ₂.eval ((N : ℂ) ^ (-s)) := by
-- proof
  classical
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have B1 := poly_form_eq (N := N) (S := Set.Ioi (max σ₀ σ₀')) (f := fun t => Z t) (P := P) (Q := 1) (P' := P') (Q' := Q') (m := m) (m' := m') h₀ (Set.Ioi_infinite _) ?_ ?_
  rotate_left
  ·
    intro t ht
    have : σ₀ < ((t : ℂ)).re := by simp only [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_left _ _) ht
    simp only [Polynomial.eval_one, mul_one]; exact h₁ _ this
  ·
    intro t ht
    have : σ₀' < ((t : ℂ)).re := by simp only [Complex.ofReal_re]; exact lt_of_le_of_lt (le_max_right _ _) ht
    exact h₆ _ this
  have B2 := poly_form_eq (N := N) (S := Set.Iio (min σ₁ σ₁')) (f := fun t => Z₀ t) (P := P₀) (Q := 1) (P' := P₁) (Q' := Q₁) (m := m₀) (m' := m₁) h₀ (Set.Iio_infinite _) ?_ ?_
  rotate_left
  ·
    intro t ht
    have : ((t : ℂ)).re < σ₁ := by simp only [Complex.ofReal_re]; exact lt_of_lt_of_le ht (min_le_left _ _)
    simp only [Polynomial.eval_one, mul_one]; exact h₂ _ this
  ·
    intro t ht
    have : ((t : ℂ)).re < σ₁' := by simp only [Complex.ofReal_re]; exact lt_of_lt_of_le ht (min_le_right _ _)
    exact h₇ _ this
  have B3 := poly_form_eq (N := N) (S := Set.univ) (f := fun t => (N : ℂ) ^ ((m₀ : ℂ) * (t : ℂ)) * P₀.eval ((N : ℂ) ^ (-(t : ℂ)))) (P := P₀) (Q := 1) (P' := Polynomial.C E * P) (Q' := 1) (m := m₀) (m' := m + e) h₀ Set.infinite_univ ?_ ?_
  rotate_left
  ·
    intro t _; simp only [Polynomial.eval_one, mul_one]
  ·
    intro t _
    simp only [Polynomial.eval_one, mul_one]
    rw [h₃, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (((m + e : ℤ)) : ℂ) * (t : ℂ) = (e : ℂ) * (t : ℂ) + (m : ℂ) * (t : ℂ) by push_cast; ring, Complex.cpow_add _ _ hN0]
    ring
  have B4 := poly_form_eq (N := N) (S := Set.univ) (f := fun t => Γ₂.eval ((N : ℂ) ^ (-(t : ℂ))) * ((N : ℂ) ^ ((m₁ : ℂ) * (t : ℂ)) * P₁.eval ((N : ℂ) ^ (-(t : ℂ)))) * Q'.eval ((N : ℂ) ^ (-(t : ℂ)))) (P := Γ₂ * P₁ * Q') (Q := 1) (P' := Γ₁ * P' * Q₁) (Q' := 1) (m := m₁) (m' := a + m') h₀ Set.infinite_univ ?_ ?_
  rotate_left
  ·
    intro t _; simp only [Polynomial.eval_one, mul_one, Polynomial.eval_mul]; ring
  ·
    intro t _
    simp only [Polynomial.eval_one, mul_one]
    rw [h₈, Polynomial.eval_mul, Polynomial.eval_mul]
    rw [show (((a + m' : ℤ)) : ℂ) * (t : ℂ) = (a : ℂ) * (t : ℂ) + (m' : ℂ) * (t : ℂ) by push_cast; ring, Complex.cpow_add _ _ hN0]
    ring
  set i₁ := (m' - m).toNat; set j₁ := (m - m').toNat
  set i₂ := (m₁ - m₀).toNat; set j₂ := (m₀ - m₁).toNat
  set i₃ := (m + e - m₀).toNat; set j₃ := (m₀ - (m + e)).toNat
  set i₄ := (a + m' - m₁).toNat; set j₄ := (m₁ - (a + m')).toNat
  have hG : Polynomial.X ^ (j₄ + j₂ + i₁ + i₃) * Γ₁ * (P * Q' * Q₁) =
      Polynomial.X ^ (i₄ + j₁ + i₂ + j₃) * (Polynomial.C E * Γ₂) * (P * Q' * Q₁) := by
    linear_combination (Polynomial.X ^ (j₄ + j₂ + i₃) * Γ₁ * Q₁) * B1 + (-(Polynomial.X ^ (i₄ + j₁ + i₃) * Γ₂ * Q')) * B2 + (Polynomial.X ^ (i₄ + j₁ + i₂) * Γ₂ * Q₁ * Q') * B3 + (-(Polynomial.X ^ (j₁ + j₂ + i₃))) * B4
  have hnz : P * Q' * Q₁ ≠ 0 := mul_ne_zero (mul_ne_zero h₉ h₄) h₅
  have hpoly : Polynomial.X ^ (j₄ + j₂ + i₁ + i₃) * Γ₁ = Polynomial.X ^ (i₄ + j₁ + i₂ + j₃) * (Polynomial.C E * Γ₂) :=
    mul_right_cancel₀ hnz hG
  have r₁ := toNat_sub_toNat m' m
  have r₂ := toNat_sub_toNat m₁ m₀
  have r₃ := toNat_sub_toNat (m + e) m₀
  have r₄ := toNat_sub_toNat (a + m') m₁
  intro s
  have := eval_identity (N := N) (A := Γ₁) (B := Polynomial.C E * Γ₂)
    (i := j₄ + j₂ + i₁ + i₃) (j := i₄ + j₁ + i₂ + j₃) (a := a) (b := e) (s := s)
    h₀ (by push_cast; omega) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C] at this
  rw [this]; ring
/--
[LanglandsTunnell_RankinSelberg_eval_mul_cpow_eq_mul_cpow_mul_eval_of_laurent_fe_of_rational_fe](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_LanglandsTunnell_RankinSelberg_eval_mul_cpow_eq_mul_cpow_mul_eval_of_laurent_fe_of_rational_fe.lean)
-/
@[path]
private lemma main
  {N : ℕ}
  {Z Z₀ : ℂ → ℂ}
  {E : ℂ}
  {P P₀ P' Q' P₁ Q₁ Γ₁ Γ₂ : Polynomial ℂ}
  {e m m₀ m' m₁ a : ℤ}
  {σ₀ σ₁ σ₀' σ₁' : ℝ}
-- given
  (h₀ : N > 1)
  (h₁ : ∀ s : ℂ, σ₀ < s.re → Z s = (N : ℂ) ^ ((m : ℂ) * s) * P.eval ((N : ℂ) ^ (-s)))
  (h₂ : ∀ s : ℂ, s.re < σ₁ → Z₀ s = (N : ℂ) ^ ((m₀ : ℂ) * s) * P₀.eval ((N : ℂ) ^ (-s)))
  (h₃ : ∀ s : ℂ, (N : ℂ) ^ ((m₀ : ℂ) * s) * P₀.eval ((N : ℂ) ^ (-s)) = (E * (N : ℂ) ^ ((e : ℂ) * s)) * ((N : ℂ) ^ ((m : ℂ) * s) * P.eval ((N : ℂ) ^ (-s))))
  (h₄ : Q' ≠ 0)
  (h₅ : Q₁ ≠ 0)
  (h₆ : ∀ s : ℂ, σ₀' < s.re → Z s * Q'.eval ((N : ℂ) ^ (-s)) = (N : ℂ) ^ ((m' : ℂ) * s) * P'.eval ((N : ℂ) ^ (-s)))
  (h₇ : ∀ s : ℂ, s.re < σ₁' → Z₀ s * Q₁.eval ((N : ℂ) ^ (-s)) = (N : ℂ) ^ ((m₁ : ℂ) * s) * P₁.eval ((N : ℂ) ^ (-s)))
  (h₈ : ∀ s : ℂ, Γ₂.eval ((N : ℂ) ^ (-s)) * ((N : ℂ) ^ ((m₁ : ℂ) * s) * P₁.eval ((N : ℂ) ^ (-s))) * Q'.eval ((N : ℂ) ^ (-s)) = Γ₁.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((a : ℂ) * s) * ((N : ℂ) ^ ((m' : ℂ) * s) * P'.eval ((N : ℂ) ^ (-s))) * Q₁.eval ((N : ℂ) ^ (-s)))
  (h₉ : P ≠ 0) :
-- imply
  ∀ s : ℂ, Γ₁.eval ((N : ℂ) ^ (-s)) * (N : ℂ) ^ ((a : ℂ) * s) = E * (N : ℂ) ^ ((e : ℂ) * s) * Γ₂.eval ((N : ℂ) ^ (-s)) :=
-- proof
  gamma_unique h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉


-- created on 2026-10-23
-- updated on 2026-12-16
