import Initialize.Tactic.Attr.Basic
import Lemma.Measure.ArchPlace
import Theorem.Int.P2MUtil
import Notation.Analysis.Real.Numbers
import Notation.Algebra.Power
open scoped Real
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
open LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace Complex Measure


p2m_open "LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.Measure.ArchPlace"
open scoped ENNReal

p2m_export "LanglandsTunnell" "signShift"
p2m_export "Measure.ArchPlace" "anglePhase complexCharFun complexCharFun_apply complexTestFun complexZeta realSign realCharFun realTestFun realZeta"
p2m_open "Measure.ArchPlace LanglandsTunnell"

private lemma mellin_gaussian_two {z : ℂ}
-- given
  (h_z : z.re > 0) :
-- imply
  mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t²)) : ℂ)) z = (2 : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) ^ (-(z / 2)) * Complex.Gamma (z / 2) := by
-- proof
  have h1 : (fun t : ℝ => (Real.exp (-(2 * Real.pi * t²)) : ℂ)) = fun t : ℝ => (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ)) (t ^ (2 : ℝ)) := by
    funext t
    have hp : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast t 2]
      norm_num
    rw [hp]
  have h2 := mellin_comp_rpow (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ)) z (2 : ℝ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h3 := mellin_comp_mul_left (fun u : ℝ => (Real.exp (-u) : ℂ)) (z / 2) h2pi
  have h4 : (fun u : ℝ => (Real.exp (-(2 * Real.pi * u)) : ℂ)) = fun u : ℝ => (fun v : ℝ => (Real.exp (-v) : ℂ)) (2 * Real.pi * u) := by
    funext u; rfl
  have h5 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2) = Complex.Gamma (z / 2) := by
    have h6 : mellin (fun v : ℝ => (Real.exp (-v) : ℂ)) (z / 2) = Complex.GammaIntegral (z / 2) := by
      rw [Complex.GammaIntegral_eq_mellin]
    rw [h6, ← Complex.Gamma_eq_integral (by simpa using h_z)]
  have hcast : z / ((2 : ℝ) : ℂ) = z / 2 := by norm_num
  rw [h1, h2, hcast, h4, h3, h5]
  rw [Complex.real_smul, smul_eq_mul]
  have habs : |(2 : ℝ)|⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [habs]
  push_cast
  ring

private lemma conj_pow_mul_pow_mul_phase_zpow {k : ℤ} {z : ℂ}
-- given
  (h_z : z ≠ 0) :
-- imply
  starRingEnd ℂ z ^ k.toNat * z ^ (-k).toNat * (z / ((‖z‖ : ℝ) : ℂ)) ^ k = ((‖z‖ : ℝ) : ℂ) ^ k.natAbs := by
-- proof
  have hr0 : ‖z‖ > 0 := norm_pos_iff.mpr h_z
  have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  if hk : 0 ≤ k then
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    have e1 : ((n : ℤ)).toNat = n := by omega
    have e2 : (-(n : ℤ)).toNat = 0 := by omega
    have e3 : ((n : ℤ)).natAbs = n := by omega
    rw [e1, e2, e3, pow_zero, mul_one, zpow_natCast, ← mul_pow]
    congr 1
    rw [← mul_div_assoc, mul_comm (starRingEnd ℂ z) z, Complex.mul_conj']
    rw [pow_two, mul_div_assoc, div_self hrC, mul_one]
  else
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -((n : ℤ) + 1) := ⟨(-k - 1).toNat, by omega⟩
    have e1 : ((-((n : ℤ) + 1))).toNat = 0 := by omega
    have e2 : ((-(-((n : ℤ) + 1)))).toNat = n + 1 := by omega
    have e3 : ((-((n : ℤ) + 1))).natAbs = n + 1 := by omega
    have e4 : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2, e3, pow_zero, one_mul, e4, zpow_neg, zpow_natCast]
    rw [← inv_pow, inv_div, ← mul_pow]
    congr 1
    rw [← mul_div_assoc, mul_comm z ((‖z‖ : ℝ) : ℂ), mul_div_assoc, div_self h_z, mul_one]

private lemma complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex {u s : ℂ} {k : ℤ}
-- given
  (h_s : (s + (u + (k.natAbs : ℂ) / 2)).re > 0) :
-- imply
  complexZeta ((2 : ℝ₊) • volume) (complexTestFun k) (complexCharFun u k) s = (Real.pi : ℂ) * Complex.Gammaℂ (s + (u + (k.natAbs : ℂ) / 2)) := by
-- proof
  set ζ : ℂ := s + (u + (k.natAbs : ℂ) / 2) with hζ
  set w : ℂ := 2 * ζ with hw
  have hhalf : w / 2 = ζ := by rw [hw]; ring
  have hw_re : w.re > 0 := by
    rw [hw]
    have h2re : (2 * ζ).re = 2 * ζ.re := by
      simp [Complex.mul_re]
    rw [h2re]
    linarith [h_s]
  have hpt : ∀ z : ℂ, z ≠ 0 →
      complexTestFun k z * charExt (complexCharFun u k) z * (‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2) = ((‖z‖ : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ) := by
    intro z hz
    have hr0 : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    have hrC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hexp : Complex.exp (-(2 * (Real.pi : ℂ) * ((‖z‖ : ℝ) : ℂ)²)) = (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring_nf
    have hphase := conj_pow_mul_pow_mul_phase_zpow (k := k) hz
    rw [charExt_of_ne_zero (complexCharFun u k) hz, complexCharFun_apply]
    simp only [complexTestFun, anglePhase, Units.val_mk0]
    calc
      _ = starRingEnd ℂ z ^ k.toNat * z ^ (-k).toNat * (z / ((‖z‖ : ℝ) : ℂ)) ^ k * ((‖z‖ : ℝ) : ℂ) ^ (2 * u) * (‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2) * Complex.exp (-(2 * (Real.pi : ℂ) * ((‖z‖ : ℝ) : ℂ)²)) := by
        ring
      _ = ((‖z‖ : ℝ) : ℂ) ^ k.natAbs * ((‖z‖ : ℝ) : ℂ) ^ (2 * u) * ((‖z‖ : ℝ) : ℂ) ^ ((2 : ℂ) * s - 2) * (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ) := by
        rw [hphase, hexp]
      _ = ((‖z‖ : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ) := by
        rw [← Complex.cpow_natCast (((‖z‖ : ℝ) : ℂ)) k.natAbs]
        rw [← Complex.cpow_add _ _ hrC, ← Complex.cpow_add _ _ hrC]
        have hexps : (k.natAbs : ℂ) + 2 * u + ((2 : ℂ) * s - 2) = w - 2 := by
          rw [hw, hζ]
          ring
        rw [hexps]
  have h0ae : ∀ᵐ (z : ℂ) ∂volume, z ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  simp only [complexZeta]
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_ofNat]
  have hcongr : (∫ z : ℂ, complexTestFun k z * charExt (complexCharFun u k) z * (‖z‖ : ℂ) ^ ((2 : ℂ) * s - 2)) = ∫ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ) := by
    refine integral_congr_ae (h0ae.mono fun z hz => ?_)
    exact hpt z hz
  rw [hcongr]
  have hpolar : (∫ z : ℂ, ((‖z‖ : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * ‖z‖²)) : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) * mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t²)) : ℂ)) w := calc
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
            (p.1 : ℂ) * (((|p.1| : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * |p.1|²)) : ℂ)) := by
          rw [← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target]
          simp_rw [Complex.norm_polarCoord_symm, Complex.real_smul]
      _ = (∫ r in Ioi (0 : ℝ), (r : ℂ) * (((|r| : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * |r|²)) : ℂ))) * ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℂ) := by
        rw [← setIntegral_prod_mul, volume_eq_prod]
        simp_rw [mul_one]
      _ = (∫ r in Ioi (0 : ℝ), (r : ℂ) * (((|r| : ℝ) : ℂ) ^ (w - 2) * (Real.exp (-(2 * Real.pi * |r|²)) : ℂ))) * ((2 * Real.pi : ℝ) : ℂ) := by
        congr 1
        simp_rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
          sub_neg_eq_add, ← two_mul, Complex.real_smul, mul_one]
      _ = ((2 * Real.pi : ℝ) : ℂ) * mellin (fun t : ℝ => (Real.exp (-(2 * Real.pi * t²)) : ℂ)) w := by
        rw [mul_comm]
        congr 1
        simp only [mellin, smul_eq_mul]
        refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
        rw [Set.mem_Ioi] at hr
        have hrne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        rw [abs_of_pos hr]
        have h1 : ((r : ℝ) : ℂ) ^ (w - 1) = (r : ℂ) * ((r : ℝ) : ℂ) ^ (w - 2) := by
          rw [show w - 1 = 1 + (w - 2) by ring, Complex.cpow_add _ _ hrne, Complex.cpow_one]
        rw [h1]
        ring
  rw [hpolar, mellin_gaussian_two hw_re, hhalf, Complex.Gammaℂ_def]
  rw [Complex.real_smul]
  push_cast
  ring
p2m_open "MeasureTheory LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.Measure.ArchPlace"
open scoped ENNReal

p2m_export "LanglandsTunnell" "signShift"
p2m_export "Measure.ArchPlace" "anglePhase complexCharFun complexCharFun_apply complexTestFun complexZeta realSign realCharFun realTestFun realZeta"
p2m_open "Measure.ArchPlace LanglandsTunnell"


p2m_open "MeasureTheory LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.Measure.ArchPlace"
open scoped ENNReal
/--
[LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_LanglandsTunnell_ArchPlace_complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex.lean)
-/

@[path]
private lemma main
  {u s : ℂ}
  {k : ℤ}
-- given
  (h_s : (s + (u + (k.natAbs : ℂ) / 2)).re > 0) :
-- imply
  complexZeta ((2 : ℝ₊) • volume) (complexTestFun k) (complexCharFun u k) s = (Real.pi : ℂ) * Complex.Gammaℂ (s + (u + (k.natAbs : ℂ) / 2)) :=
-- proof
  complexZeta_complexTestFun_complexCharFun_eq_pi_mul_GammaComplex (u := u) (s := s) (k := k) h_s


-- created on 2026-10-23
-- updated on 2026-12-16
