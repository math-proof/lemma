module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Polynomial


/--
[Polynomial.derivative_eq_zero_of_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma main
  [Field k]
  {t : k[X]}
-- given
  (h_p2 : (2 : k) ≠ 0)
  (h_t : t ≠ 0)
  (h : derivative (t²) = 0) :
-- imply
  derivative t = 0 := by
-- proof
  have h1 : C 2 * t * derivative t = 0 := by
    have h2 : derivative (t²) = C 2 * t * derivative t := by
      rw [derivative_pow]; ring_nf
    rwa [h2] at h
  have h2_ne : (C (2 : k) : k[X]) ≠ 0 := fun h => h_p2 (C_eq_zero.mp h)
  obtain h2 | h3 := mul_eq_zero.mp h1
  ·
    obtain h4 | h5 := mul_eq_zero.mp h2
    · exact absurd h4 h2_ne
    · exact absurd h5 h_t
  · exact h3

/--
[wronskian_from_curve_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma wronskian_from_curve_eq_path
  [Field k]
  {v s t f₁ w : k[X]}
-- given
  (h_v_ne : v ≠ 0)
  (h_curve : v³ * s² * f₁ = t² * w)
  (h_v' : derivative v = 0)
  (h_w' : derivative w = 0) :
-- imply
  (s² * f₁).wronskian (t²) = 0 := by
-- proof
  have hcurve2 : v³ * (s² * f₁) = t² * w := by linear_combination h_curve
  have lhs_d : derivative (v³ * (s² * f₁)) = v³ * derivative (s² * f₁) := by
    rw [derivative_mul, derivative_pow, h_v']; ring
  have rhs_d : derivative (t² * w) = derivative (t²) * w := by
    rw [derivative_mul, h_w', mul_zero, add_zero]
  have h_diff : v³ * derivative (s² * f₁) = derivative (t²) * w := by
    have h := congr_arg derivative hcurve2
    rwa [lhs_d, rhs_d] at h
  have key : v³ * (s² * f₁ * derivative (t²) - derivative (s² * f₁) * t²) = 0 := by
    linear_combination derivative (t²) * hcurve2 - t² * h_diff
  simp only [wronskian]
  exact or_iff_not_imp_left.mp (mul_eq_zero.mp key) (pow_ne_zero _ h_v_ne)

/--
[lemma_5_3_x](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma lemma_5_3_x_path
  [Field k]
  {p : ℕ} [CharP k p]
  {u v : k[X]}
-- given
  (h_p : p ≠ 0)
  (h_cop : IsCoprime u v)
  (h_insep : derivative u * v - u * derivative v = 0) :
-- imply
  ∃ f g : k[X], expand k p f = u ∧ expand k p g = v := by
-- proof
  have hwronskian : u.wronskian v = 0 := by
    simp only [wronskian]; linear_combination -h_insep
  have ⟨h_u', h_v'⟩ := h_cop.wronskian_eq_zero_iff.mp hwronskian
  exact ⟨contract p u, contract p v, expand_contract p h_u' h_p, expand_contract p h_v' h_p⟩

/--
[coprime_s2f1_t2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma coprime_s2f1_t2_path
  [Field k]
  {s t f₁ : k[X]}
-- given
  (h_cop_st : IsCoprime s t)
  (h_cop_ft : IsCoprime f₁ t) :
-- imply
  IsCoprime (s² * f₁) (t²) :=
-- proof
  (h_cop_st.pow_left.pow_right).mul_left h_cop_ft.pow_right

/--
[dvd_of_dvd_mul_isUnit_poly](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma dvd_of_dvd_mul_isUnit_poly_path
  [Field k]
  {a b c : k[X]}
-- given
  (h_u : IsUnit a)
  (h : c ∣ a * b) :
-- imply
  c ∣ b := by
-- proof
  obtain ⟨d, hd⟩ := h
  obtain ⟨u, rfl⟩ := h_u
  refine ⟨↑u⁻¹ * d, ?_⟩
  rw [show b = ↑u⁻¹ * (↑u * b) by simp [Units.inv_mul_cancel_left], hd]
  ring

/--
[sep_dvd_of_deriv_sq_mul_pow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma sep_dvd_of_deriv_sq_mul_pow_path
  [Field k]
  {r f₁ : k[X]}
  {m : ℕ}
-- given
  (h_m : m > 0)
  (h_Cm : (m : k) ≠ 0)
  (h_f₁_sep : f₁.Separable)
  (h_deriv : derivative (r² * f₁ ^ m) = 0) :
-- imply
  f₁ ∣ r := by
-- proof
  have hf₁_sf := h_f₁_sep.squarefree
  have hf₁_ne := hf₁_sf.ne_zero
  have h1 : derivative (r²) * f₁ ^ m + r² * derivative (f₁ ^ m) = 0 := by
    simpa only [derivative_mul] using h_deriv
  rw [derivative_pow f₁ m] at h1
  have h2 : f₁ ^ (m - 1) * (derivative (r²) * f₁ + C (↑m : k) * r² * derivative f₁) = 0 := by
    have : f₁ ^ m = f₁ * f₁ ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt h_m)]
    rw [this] at h1
    have eq : derivative (r²) * (f₁ * f₁ ^ (m - 1)) + r² * (C (↑m : k) * f₁ ^ (m - 1) * derivative f₁) =
      f₁ ^ (m - 1) * (derivative (r²) * f₁ + C (↑m : k) * r² * derivative f₁) := by ring
    rwa [eq] at h1
  have h3 : derivative (r²) * f₁ + C (↑m : k) * r² * derivative f₁ = 0 :=
    or_iff_not_imp_left.mp (mul_eq_zero.mp h2) (pow_ne_zero _ hf₁_ne)
  apply (hf₁_sf.dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)).mp
  apply dvd_of_dvd_mul_isUnit_poly_path
  ·
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h_Cm)
  ·
    apply h_f₁_sep.dvd_of_dvd_mul_right
    rw [(neg_eq_of_add_eq_zero_right h3).symm]
    exact dvd_neg.mpr (dvd_mul_left f₁ _)

/--
[insep_y_factor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma insep_y_factor_path
  [Field k]
  {p : ℕ} [CharP k p]
  {s f₁ : k[X]}
-- given
  (h_p : p ≠ 0)
  (h_p2 : (2 : k) ≠ 0)
  (h_s : s ≠ 0)
  (h_f₁_sep : f₁.Separable)
  (h_deriv : derivative (s² * f₁) = 0) :
-- imply
  ∃ g₂ : k[X], s² * f₁ = HPow.hPow (expand k p g₂) 2 * f₁ ^ p := by
-- proof
  have hf₁_ne := h_f₁_sep.squarefree.ne_zero
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero k p).resolve_right h_p
  have hp2n : p ≠ 2 := by intro h; subst h; exact h_p2 (CharP.cast_eq_zero k 2)
  have key : ∀ n : ℕ, n ≤ (p - 1) / 2 →
    ∃ r : k[X], s = f₁ ^ n * r ∧
      derivative (r² * f₁ ^ (2 * n + 1)) = 0 ∧ r ≠ 0 := by
    intro n hn
    induction n with
    | zero => exact ⟨s, by simp, by simpa using h_deriv, h_s⟩
    | succ n ih =>
      obtain ⟨r, hrs, hrd, hr_ne⟩ := ih (le_of_lt (Nat.lt_of_succ_le hn))
      have h_lt : 2 * n + 1 < p := by
        have := Nat.lt_of_succ_le hn; omega
      obtain ⟨r', rfl⟩ := sep_dvd_of_deriv_sq_mul_pow_path (by omega)
        (fun h => Nat.not_dvd_of_pos_of_lt (by omega) h_lt
          ((CharP.cast_eq_zero_iff k p _).mp h)) h_f₁_sep hrd
      refine ⟨r', ?_, ?_, ?_⟩
      · rw [hrs, pow_succ, mul_assoc]
      · rwa [show (f₁ * r')² * f₁ ^ (2 * n + 1) =
          r'² * f₁ ^ (2 * (n + 1) + 1) by ring_nf] at hrd
      ·
        intro h
        apply hr_ne
        rw [h, mul_zero]
  obtain ⟨r, hrs, hrd, hr_ne⟩ := key ((p - 1) / 2) le_rfl
  have h_exp : 2 * ((p - 1) / 2) + 1 = p := by
    obtain ⟨k, hk⟩ := Nat.Prime.odd_of_ne_two hp_prime hp2n; omega
  rw [h_exp] at hrd
  have h_dr2_zero : derivative (r²) = 0 := by
    have h_fp : derivative (f₁ ^ p) = 0 := by
      rw [derivative_pow]
      simp
    have h := hrd
    rw [derivative_mul, h_fp, mul_zero, add_zero] at h
    exact or_iff_not_imp_right.mp (mul_eq_zero.mp h) (pow_ne_zero _ hf₁_ne)
  have hr'_zero := main h_p2 hr_ne h_dr2_zero
  refine ⟨contract p r, ?_⟩
  calc
    _ = (f₁ ^ ((p - 1) / 2) * r)² * f₁ := by rw [hrs]
    _ = r² * f₁ ^ (2 * ((p - 1) / 2) + 1) := by ring
    _ = r² * f₁ ^ p := by rw [h_exp]
    _ = (expand k p (contract p r))² * f₁ ^ p := by rw [expand_contract p hr'_zero h_p]

/--
[lemma_5_3_y_deriv_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma lemma_5_3_y_deriv_t_path
  [Field k]
  {v s t f₁ w : k[X]}
-- given
  (h_p2 : (2 : k) ≠ 0)
  (h_v_ne : v ≠ 0)
  (h_t_ne : t ≠ 0)
  (h_cop_st : IsCoprime s t)
  (h_cop_ft : IsCoprime f₁ t)
  (h_curve : v³ * s² * f₁ = t² * w)
  (h_v' : derivative v = 0)
  (h_w' : derivative w = 0) :
-- imply
  derivative t = 0 :=
-- proof
  main h_p2 h_t_ne
    ((coprime_s2f1_t2_path h_cop_st h_cop_ft).wronskian_eq_zero_iff.mp
      (wronskian_from_curve_eq_path h_v_ne h_curve h_v' h_w')).2

/--
[lemma_5_3](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Lemma53.lean)
-/
@[path]
private lemma lemma_5_3_path
  [Field k]
  {p : ℕ} [CharP k p]
  {u v s t f₁ w : k[X]}
-- given
  (h_p : p ≠ 0)
  (h_p2 : (2 : k) ≠ 0)
  (h_cop_uv : IsCoprime u v)
  (h_cop_st : IsCoprime s t)
  (h_cop_ft : IsCoprime f₁ t)
  (h_v_ne : v ≠ 0)
  (h_t_ne : t ≠ 0)
  (h_s_ne : s ≠ 0)
  (h_f₁_sep : f₁.Separable)
  (h_insep : derivative u * v - u * derivative v = 0)
  (h_curve : v³ * s² * f₁ = t² * w)
  (h_w' : derivative w = 0) :
-- imply
  (∃ f g : k[X], expand k p f = u ∧ expand k p g = v) ∧ (∃ t₀ : k[X], expand k p t₀ = t) ∧ (∃ g₂ : k[X], s² * f₁ = HPow.hPow (expand k p g₂) 2 * f₁ ^ p) := by
-- proof
  have hwronskian : u.wronskian v = 0 := by
    simp only [wronskian]; linear_combination -h_insep
  have ⟨h_u', h_v'⟩ := h_cop_uv.wronskian_eq_zero_iff.mp hwronskian
  refine ⟨⟨contract p u, contract p v, expand_contract p h_u' h_p, expand_contract p h_v' h_p⟩,
    ?_, ?_⟩
  ·
    exact ⟨contract p t, expand_contract p
      (lemma_5_3_y_deriv_t_path h_p2 h_v_ne h_t_ne h_cop_st h_cop_ft h_curve h_v' h_w') h_p⟩
  ·
    exact insep_y_factor_path h_p h_p2 h_s_ne h_f₁_sep
      ((coprime_s2f1_t2_path h_cop_st h_cop_ft).wronskian_eq_zero_iff.mp
        (wronskian_from_curve_eq_path h_v_ne h_curve h_v' h_w')).1


public abbrev Polynomial.derivative_eq_zero_of_sq
  [Field k]
  {t : k[X]}
-- given
  (hp2 : (2 : k) ≠ 0)
  (ht : t ≠ 0)
  (h : derivative (t²) = 0) :
-- imply
  derivative t = 0 :=
-- proof
  main hp2 ht h

public abbrev wronskian_from_curve_eq
  [Field k]
  {v s t f₁ w : k[X]}
-- given
  (hv_ne : v ≠ 0)
  (hcurve : v³ * s² * f₁ = t² * w)
  (hv' : derivative v = 0)
  (hw' : derivative w = 0) :
-- imply
  (s² * f₁).wronskian (t²) = 0 :=
-- proof
  wronskian_from_curve_eq_path hv_ne hcurve hv' hw'

public abbrev lemma_5_3_x
  [Field k]
  {p : ℕ}
  [CharP k p]
  {u v : k[X]}
-- given
  (hp : p ≠ 0)
  (hcop : IsCoprime u v)
  (hinsep : derivative u * v - u * derivative v = 0) :
-- imply
  ∃ f g : k[X], expand k p f = u ∧ expand k p g = v :=
-- proof
  lemma_5_3_x_path hp hcop hinsep

public abbrev coprime_s2f1_t2
  [Field k]
  {s t f₁ : k[X]}
-- given
  (hcop_st : IsCoprime s t)
  (hcop_ft : IsCoprime f₁ t) :
-- imply
  IsCoprime (s² * f₁) (t²) :=
-- proof
  coprime_s2f1_t2_path hcop_st hcop_ft

public abbrev dvd_of_dvd_mul_isUnit_poly
  [Field k]
  {a b c : k[X]}
-- given
  (hu : IsUnit a)
  (h : c ∣ a * b) :
-- imply
  c ∣ b :=
-- proof
  dvd_of_dvd_mul_isUnit_poly_path hu h

public abbrev sep_dvd_of_deriv_sq_mul_pow
  [Field k]
  {r f₁ : k[X]}
  {m : ℕ}
-- given
  (hm : m > 0)
  (hCm : (m : k) ≠ 0)
  (hf₁_sep : f₁.Separable)
  (h_deriv : derivative (r² * f₁ ^ m) = 0) :
-- imply
  f₁ ∣ r :=
-- proof
  sep_dvd_of_deriv_sq_mul_pow_path hm hCm hf₁_sep h_deriv

public abbrev insep_y_factor
  [Field k]
  {p : ℕ}
  [CharP k p]
  {s f₁ : k[X]}
-- given
  (hp : p ≠ 0)
  (hp2 : (2 : k) ≠ 0)
  (hs : s ≠ 0)
  (hf₁_sep : f₁.Separable)
  (h_deriv : derivative (s² * f₁) = 0) :
-- imply
  ∃ g₂ : k[X], s² * f₁ = HPow.hPow (expand k p g₂) 2 * f₁ ^ p :=
-- proof
  insep_y_factor_path hp hp2 hs hf₁_sep h_deriv

public abbrev lemma_5_3_y_deriv_t
  [Field k]
  {v s t f₁ w : k[X]}
-- given
  (hp2 : (2 : k) ≠ 0)
  (hv_ne : v ≠ 0)
  (ht_ne : t ≠ 0)
  (hcop_st : IsCoprime s t)
  (hcop_ft : IsCoprime f₁ t)
  (hcurve : v³ * s² * f₁ = t² * w)
  (hv' : derivative v = 0)
  (hw' : derivative w = 0) :
-- imply
  derivative t = 0 :=
-- proof
  lemma_5_3_y_deriv_t_path hp2 hv_ne ht_ne hcop_st hcop_ft hcurve hv' hw'

public abbrev lemma_5_3
  [Field k]
  {p : ℕ}
  [CharP k p]
  {u v s t f₁ w : k[X]}
-- given
  (hp : p ≠ 0)
  (hp2 : (2 : k) ≠ 0)
  (hcop_uv : IsCoprime u v)
  (hcop_st : IsCoprime s t)
  (hcop_ft : IsCoprime f₁ t)
  (hv_ne : v ≠ 0)
  (ht_ne : t ≠ 0)
  (hs_ne : s ≠ 0)
  (hf₁_sep : f₁.Separable)
  (hinsep : derivative u * v - u * derivative v = 0)
  (hcurve : v³ * s² * f₁ = t² * w)
  (hw' : derivative w = 0) :
-- imply
  (∃ f g : k[X], expand k p f = u ∧ expand k p g = v) ∧ (∃ t₀ : k[X], expand k p t₀ = t) ∧ (∃ g₂ : k[X], s² * f₁ = HPow.hPow (expand k p g₂) 2 * f₁ ^ p) :=
-- proof
  lemma_5_3_path hp hp2 hcop_uv hcop_st hcop_ft hv_ne ht_ne hs_ne hf₁_sep hinsep hcurve hw'


-- created on 2026-10-23
-- updated on 2026-12-17
