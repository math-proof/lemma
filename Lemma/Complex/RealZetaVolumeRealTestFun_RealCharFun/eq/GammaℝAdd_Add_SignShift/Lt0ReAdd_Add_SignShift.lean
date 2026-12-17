import Lemma.Measure.ArchPlace
import Initialize.Tactic.Attr.Basic
import Def.LanglandsTunnell_ArchEpsilon
import Theorem.Int.P2MUtil
import Notation.Algebra.Power
open scoped Real
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
open LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace Complex Measure


/--
[LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.lean)
-/

private lemma integral_comp_abs_cx {f : ℝ → ℂ} :
-- imply
  ∫ x, f |x| = 2 * ∫ x in Ioi (0 : ℝ), f x := by
-- proof
  have eq : ∫ (x : ℝ) in Ioi 0, f |x| = ∫ (x : ℝ) in Ioi 0, f x := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun _ h_x => ?_)
    rw [abs_eq_self.mpr (le_of_lt h_x)]
  if hf : IntegrableOn (fun x => f |x|) (Ioi 0) then
  ·
    have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
      exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
    calc
      _ = (∫ x in Iic 0, f |x|) + ∫ x in Ioi 0, f |x| := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi int_Iic hf,
          Iic_union_Ioi, Measure.restrict_univ]
      _ = 2 * ∫ x in Ioi 0, f x := by
        rw [two_mul, eq]
        congr! 1
        rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
        refine setIntegral_congr_fun measurableSet_Iic (fun _ h_x => ?_)
        rw [abs_eq_neg_self.mpr h_x]
  else
    have : ¬ Integrable (fun x => f |x|) := by
      contrapose hf
      exact hf.integrableOn
    rw [← eq, integral_undef hf, integral_undef this, mul_zero]

private lemma mellin_gaussian {z : ℂ}
-- given
  (h_z : z.re > 0) :
-- imply
  mellin (fun t : ℝ => (Real.exp (-(Real.pi * t²)) : ℂ)) z = (2 : ℂ)⁻¹ * (Real.pi : ℂ) ^ (-(z / 2)) * Complex.Gamma (z / 2) := by
-- proof
  have h1 : (fun t : ℝ => (Real.exp (-(Real.pi * t²)) : ℂ)) = fun t : ℝ => (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ)) (t ^ (2 : ℝ)) := by
    funext t
    have hp : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast t 2]
      norm_num
    rw [hp]
  have h2 := mellin_comp_rpow (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ)) z (2 : ℝ)
  have h3 := mellin_comp_mul_left (fun u : ℝ => (Real.exp (-u) : ℂ)) (z / 2) Real.pi_pos
  have h4 : (fun u : ℝ => (Real.exp (-(Real.pi * u)) : ℂ)) = fun u : ℝ => (fun v : ℝ => (Real.exp (-v) : ℂ)) (Real.pi * u) := by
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

private lemma realCharFun_val
-- given
  (u : ℂ) (a : ZMod 2) (x : ℝˣ) :
-- imply
  ((realCharFun u a x : ℂˣ) : ℂ) = ((‖(x : ℝ)‖ : ℝ) : ℂ) ^ u * (((x : ℝ) : ℂ) / ((‖(x : ℝ)‖ : ℝ) : ℂ)) ^ (a.val : ℕ) := by
-- proof
  simp only [realCharFun, realSign, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_mk0]

private lemma pow_mul_sign_pow
  {x : ℝ}
-- given
  (h_x : x ≠ 0) (n : ℕ) :
-- imply
  (x : ℂ) ^ n * ((x : ℂ) / ((‖x‖ : ℝ) : ℂ)) ^ n = ((|x| : ℝ) : ℂ) ^ n := by
-- proof
  rw [← mul_pow]
  congr 1
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast h_x
  obtain hneg | hpos := lt_or_gt_of_ne h_x
  ·
    rw [Real.norm_eq_abs, abs_of_neg hneg]
    push_cast
    rw [div_neg, div_self hxC]
    ring
  ·
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    rw [div_self hxC]
    ring

private lemma signShift_eq_val
-- given
  (a : ZMod 2) :
-- imply
  signShift a = (a.val : ℂ) := by
-- proof
  if h : a = 0 then
  ·
    subst h
    unfold signShift
    rw [ite_eq_left rfl, ZMod.val_zero, Nat.cast_zero]
  else
    have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    have h1 : a = 1 := (h01 a).resolve_left h
    subst h1
    unfold signShift
    rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    have hv : ((1 : ZMod 2)).val = 1 := by decide
    rw [hv, Nat.cast_one]

private lemma realZeta_realTestFun_realCharFun_eq_GammaReal
  {u s : ℂ} {a : ZMod 2}
-- given
  (h_s : (s + (u + signShift a)).re > 0) :
-- imply
  realZeta volume (realTestFun a) (realCharFun u a) s = Complex.Gammaℝ (s + (u + signShift a)) := by
-- proof
  set z : ℂ := s + (u + signShift a) with hzdef
  have hav : (a.val : ℂ) = signShift a := (signShift_eq_val a).symm
  have hpt : ∀ x : ℝ, x ≠ 0 →
      realTestFun a x * charExt (realCharFun u a) x * (‖x‖ : ℂ) ^ (s - 1) = ((|x| : ℝ) : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * |x|²)) : ℂ) := by
    intro x h_x
    have habs0 : (0 : ℝ) < |x| := abs_pos.mpr h_x
    have habsC : ((|x| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast habs0.ne'
    rw [charExt_of_ne_zero (realCharFun u a) h_x, realCharFun_val]
    simp only [realTestFun, Units.val_mk0]
    have hexp : Complex.exp (-(↑Real.pi * (x : ℂ)²)) = (Real.exp (-(Real.pi * |x|²)) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast [sq_abs]
      ring_nf
    have hnorm : ((‖x‖ : ℝ) : ℂ) = ((|x| : ℝ) : ℂ) := by
      norm_cast
    calc
      _ = ↑x ^ a.val * Complex.exp (-(↑Real.pi * (x : ℂ)²)) * (((‖x‖ : ℝ) : ℂ) ^ u * ((x : ℂ) / ((‖x‖ : ℝ) : ℂ)) ^ (a.val : ℕ)) * (‖x‖ : ℂ) ^ (s - 1) := rfl
      _ = (x : ℂ) ^ (a.val : ℕ) * ((x : ℂ) / ((‖x‖ : ℝ) : ℂ)) ^ (a.val : ℕ) * ((‖x‖ : ℝ) : ℂ) ^ u * ((‖x‖ : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-(↑Real.pi * (x : ℂ)²)) := by ring
      _ = ((|x| : ℝ) : ℂ) ^ (a.val : ℕ) * ((|x| : ℝ) : ℂ) ^ u * ((|x| : ℝ) : ℂ) ^ (s - 1) * (Real.exp (-(Real.pi * |x|²)) : ℂ) := by
        rw [pow_mul_sign_pow (x := x) h_x, hnorm, hexp]
      _ = ((|x| : ℝ) : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * |x|²)) : ℂ) := by
        rw [← Complex.cpow_natCast ((|x| : ℝ) : ℂ) a.val]
        rw [← Complex.cpow_add _ _ habsC, ← Complex.cpow_add _ _ habsC]
        congr 2
        rw [hav, hzdef]
        ring
  have h0ae : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hcongr : realZeta volume (realTestFun a) (realCharFun u a) s = ∫ x : ℝ, (fun t : ℝ => (t : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * t²)) : ℂ)) |x| := by
    simp only [realZeta]
    refine integral_congr_ae (h0ae.mono fun x h_x => ?_)
    exact hpt x h_x
  rw [hcongr, integral_comp_abs_cx
    (f := fun t : ℝ => (t : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * t²)) : ℂ))]
  have hmel : (∫ x in Ioi (0:ℝ),
        (fun t : ℝ => (t : ℂ) ^ (z - 1) * (Real.exp (-(Real.pi * t²)) : ℂ)) x) = mellin (fun t : ℝ => (Real.exp (-(Real.pi * t²)) : ℂ)) z := by
    simp only [mellin, smul_eq_mul]
  rw [hmel, mellin_gaussian h_s]
  rw [Complex.Gammaℝ_def, neg_div]
  ring
p2m_open "LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.Measure.ArchPlace"
open scoped ENNReal

p2m_export "LanglandsTunnell" "signShift"
p2m_export "Measure.ArchPlace" "anglePhase complexCharFun complexCharFun_apply complexTestFun complexZeta realSign realCharFun realTestFun realZeta"
p2m_open "Measure.ArchPlace LanglandsTunnell"

p2m_open "MeasureTheory LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.Measure.ArchPlace"
open scoped ENNReal

p2m_export "LanglandsTunnell" "signShift"
p2m_export "Measure.ArchPlace" "anglePhase complexCharFun complexCharFun_apply complexTestFun complexZeta realSign realCharFun realTestFun realZeta"
p2m_open "Measure.ArchPlace LanglandsTunnell"


p2m_open "MeasureTheory LanglandsTunnell P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.LanglandsTunnell LanglandsTunnell.TateLocal Measure.ArchPlace P2MW.S_LanglandsTunnell_ArchPlace_realZeta_realTestFun_realCharFun_eq_GammaReal.Measure.ArchPlace"
@[path]
private lemma main
  {u s : ℂ}
  {a : ZMod 2}
-- given
  (h_s : (s + (u + signShift a)).re > 0) :
-- imply
  realZeta volume (realTestFun a) (realCharFun u a) s = Complex.Gammaℝ (s + (u + signShift a)) :=
-- proof
  realZeta_realTestFun_realCharFun_eq_GammaReal (u := u) (s := s) (a := a) h_s


-- created on 2026-10-23
-- updated on 2026-12-17
