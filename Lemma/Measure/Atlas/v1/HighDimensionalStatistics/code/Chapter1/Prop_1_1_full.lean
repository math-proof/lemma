import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter1.Prop_1_1
open MeasureTheory Set Real Filter Topology ProbabilityTheory ENNReal


namespace Rigollet.Chapter1

/--
[gaussianPDFReal_zero_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianPDFReal_zero_one
  {x : ℝ} :
-- imply
  gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2)) := by
-- proof
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, sq]
  ring_nf

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[gaussianReal_Iio_neg_eq_Ioi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianReal_Iio_neg_eq_Ioi
  {t : ℝ} :
-- imply
  gaussianReal 0 1 (Iio (-t)) = gaussianReal 0 1 (Ioi t) := by
-- proof
  have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  simp only [neg_zero] at hmap
  have hpre : (fun x : ℝ => -x) ⁻¹' (Ioi t) = Iio (-t) := by ext x; simp
  conv_lhs => rw [← hpre]
  rw [← Measure.map_apply (by fun_prop) measurableSet_Ioi, hmap]

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_upper](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_upper
  {t : ℝ}
-- given
  (ht : 0 < t) :
-- imply
  gaussianReal 0 1 (Ioi t) ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) := by
-- proof
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  apply ENNReal.ofReal_le_ofReal
  have h_eq : ∫ x in Ioi t, gaussianPDFReal 0 1 x =
    (√(2 * π))⁻¹ * ∫ x in Ioi t, rexp (-(x ^ 2 / 2)) := by
    have hf : (fun x => gaussianPDFReal 0 1 x) =
      (fun x => (√(2 * π))⁻¹ * rexp (-(x ^ 2 / 2))) := by
      funext x; exact gaussianPDFReal_zero_one
    rw [hf, integral_const_mul]
  rw [h_eq]
  calc (√(2 * π))⁻¹ * ∫ x in Ioi t, rexp (-(x ^ 2 / 2))
    ≤ (√(2 * π))⁻¹ * (t⁻¹ * rexp (-(t ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left (proposition_1_1_mills_inequality ht) (by positivity)
    _ = (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2)) := by ring

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_lower](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_lower
  {t : ℝ}
-- given
  (ht : 0 < t) :
-- imply
  gaussianReal 0 1 (Iio (-t)) ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) := by
-- proof
  rw [gaussianReal_Iio_neg_eq_Ioi]
  exact proposition_1_1_mills_prob_upper ht

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_abs](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_abs
  {t : ℝ}
-- given
  (ht : 0 < t) :
-- imply
  gaussianReal 0 1 {x : ℝ | t < |x|} ≤ ENNReal.ofReal (2 * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) := by
-- proof
  have hset : {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Iio]
    constructor
    · intro h
      by_cases hx : 0 ≤ x
      · left; rwa [abs_of_nonneg hx] at h
      · push Not at hx; right; rw [abs_of_neg hx] at h; linarith
    · rintro (h | h)
      · exact lt_of_lt_of_le h (le_abs_self x)
      · have : -x ≤ |x| := neg_le_abs x; linarith
  rw [hset]
  have hdisj : Disjoint (Ioi t) (Iio (-t)) := by
    rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩
    simp only [mem_Ioi, mem_Iio] at h1 h2; linarith
  rw [measure_union hdisj measurableSet_Iio]
  rw [gaussianReal_Iio_neg_eq_Ioi]
  have hupper := proposition_1_1_mills_prob_upper ht
  have hnn : 0 ≤ (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2)) := by positivity
  calc gaussianReal 0 1 (Ioi t) + gaussianReal 0 1 (Ioi t)
    ≤ ENNReal.ofReal ((√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) +
      ENNReal.ofReal ((√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) :=
      add_le_add hupper hupper
    _ = ENNReal.ofReal (2 * ((√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2)))) := by
      rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
    _ = ENNReal.ofReal (2 * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / 2))) := by
      congr 1; ring

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[gaussianReal_shift_Ioi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianReal_shift_Ioi
  {m : ℝ}
  {v : NNReal}
  {s : ℝ} :
-- imply
  gaussianReal m v (Ioi (m + s)) = gaussianReal 0 v (Ioi s) := by
-- proof
  have hmap := gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) m
  simp only [zero_add] at hmap
  rw [← hmap, Measure.map_apply (measurable_add_const m) measurableSet_Ioi]
  congr 1; ext x; simp only [mem_preimage, mem_Ioi]
  constructor <;> intro h <;> linarith

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[gaussianReal_shift_Iio](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianReal_shift_Iio
  {m : ℝ}
  {v : NNReal}
  {s : ℝ} :
-- imply
  gaussianReal m v (Iio (m + s)) = gaussianReal 0 v (Iio s) := by
-- proof
  have hmap := gaussianReal_map_add_const (μ := (0 : ℝ)) (v := v) m
  simp only [zero_add] at hmap
  rw [← hmap, Measure.map_apply (measurable_add_const m) measurableSet_Iio]
  congr 1; ext x; simp only [mem_preimage, mem_Iio]
  constructor <;> intro h <;> linarith

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[gaussianReal_zero_scale_Ioi_div](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianReal_zero_scale_Ioi_div
  {σ t : ℝ}
-- given
  (hσ : 0 < σ) :
-- imply
  gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Ioi t) = gaussianReal 0 1 (Ioi (t / σ)) := by
-- proof
  have hmap : (gaussianReal 0 1).map (σ * ·) = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    have := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := 1) σ
    simp only [mul_zero, mul_one] at this
    exact this
  rw [← hmap, Measure.map_apply (measurable_const_mul σ) measurableSet_Ioi]
  congr 1; ext x; simp only [mem_preimage, mem_Ioi]
  rw [div_lt_iff₀ hσ, mul_comm]

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[gaussianReal_zero_Iio_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussianReal_zero_Iio_neg
  {v : NNReal}
  {s : ℝ} :
-- imply
  gaussianReal 0 v (Iio (-s)) = gaussianReal 0 v (Ioi s) := by
-- proof
  have hmap_neg := gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
  simp only [neg_zero] at hmap_neg
  have hpre : (fun x : ℝ => -x) ⁻¹' (Ioi s) = Iio (-s) := by ext x; simp
  conv_lhs => rw [← hpre]
  rw [← Measure.map_apply (by fun_prop) measurableSet_Ioi, hmap_neg]

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_upper_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_upper_general
  {m : ℝ}
  {σ : ℝ}
  {t : ℝ}
-- given
  (hσ : 0 < σ)
  (ht : 0 < t) :
-- imply
  gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ (Ioi (m + t)) ≤ ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) := by
-- proof
  rw [gaussianReal_shift_Ioi (m := m) (v := (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) (s := t)]
  rw [gaussianReal_zero_scale_Ioi_div (σ := σ) (t := t) hσ]
  have htσ : 0 < t / σ := div_pos ht hσ
  have h := proposition_1_1_mills_prob_upper htσ
  convert h using 2
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have ht' : t ≠ 0 := ne_of_gt ht
  field_simp [hσ', ht']

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_lower_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_lower_general
  {m : ℝ}
  {σ : ℝ}
  {t : ℝ}
-- given
  (hσ : 0 < σ)
  (ht : 0 < t) :
-- imply
  gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ (Iio (m - t)) ≤ ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) := by
-- proof
  have hshift : m - t = m + (-t) := by ring
  rw [hshift]
  rw [gaussianReal_shift_Iio (m := m) (v := (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) (s := -t)]
  rw [gaussianReal_zero_Iio_neg (v := (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) (s := t)]
  rw [gaussianReal_zero_scale_Ioi_div (σ := σ) (t := t) hσ]
  have htσ : 0 < t / σ := div_pos ht hσ
  have h := proposition_1_1_mills_prob_upper htσ
  convert h using 2
  have hσ' : σ ≠ 0 := ne_of_gt hσ
  have ht' : t ≠ 0 := ne_of_gt ht
  field_simp [hσ', ht']

end Rigollet.Chapter1

namespace Rigollet.Chapter1

/--
[proposition_1_1_mills_prob_abs_general](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma proposition_1_1_mills_prob_abs_general
  {m : ℝ}
  {σ : ℝ}
  {t : ℝ}
-- given
  (hσ : 0 < σ)
  (ht : 0 < t) :
-- imply
  gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ {x : ℝ | t < |x - m|} ≤ ENNReal.ofReal (2 * σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) := by
-- proof
  have hset : {x : ℝ | t < |x - m|} = Ioi (m + t) ∪ Iio (m - t) := by
    ext x
    simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Iio]
    constructor
    · intro h
      by_cases hx : 0 ≤ x - m
      · left; rw [abs_of_nonneg hx] at h; linarith
      · push Not at hx; right; rw [abs_of_neg hx] at h; linarith
    · rintro (h | h)
      · have : x - m > t := by linarith
        exact lt_of_lt_of_le this (le_abs_self (x - m))
      · have : -(x - m) > t := by linarith
        calc t < -(x - m) := this
          _ ≤ |x - m| := neg_le_abs (x - m)
  rw [hset]
  have hdisj : Disjoint (Ioi (m + t)) (Iio (m - t)) := by
    rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩
    simp only [mem_Ioi, mem_Iio] at h1 h2; linarith
  rw [measure_union hdisj measurableSet_Iio]
  have hupper := proposition_1_1_mills_prob_upper_general (m := m) hσ ht
  have hlower := proposition_1_1_mills_prob_lower_general (m := m) hσ ht
  have hnn : 0 ≤ σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2))) := by positivity
  calc gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ (Ioi (m + t)) +
    gaussianReal m ⟨σ ^ 2, sq_nonneg σ⟩ (Iio (m - t))
    ≤ ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) +
      ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) :=
      add_le_add hupper hlower
    _ = ENNReal.ofReal (2 * (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2))))) := by
      rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring
    _ = ENNReal.ofReal (2 * σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) := by
      congr 1; ring
end Rigollet.Chapter1


namespace GaussianTailBound

/--
[gaussian_tail_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Prop_1_1_full.lean)
-/
lemma gaussian_tail_bound
  {μ : ℝ}
  {σ : ℝ}
  {t : ℝ}
-- given
  (hσ : σ > 0)
  (ht : t > 0) :
-- imply
  gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Ioi (μ + t)) ≤ ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) ∧ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ (Iio (μ - t)) ≤ ENNReal.ofReal (σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) ∧ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ {x : ℝ | t < |x - μ|} ≤ ENNReal.ofReal (2 * σ * (√(2 * π))⁻¹ * t⁻¹ * rexp (-(t ^ 2 / (2 * σ ^ 2)))) :=
-- proof
  ⟨Rigollet.Chapter1.proposition_1_1_mills_prob_upper_general (m := μ) hσ ht,
    Rigollet.Chapter1.proposition_1_1_mills_prob_lower_general (m := μ) hσ ht,
    Rigollet.Chapter1.proposition_1_1_mills_prob_abs_general (m := μ) hσ ht⟩

end GaussianTailBound


-- created on 2026-10-23
-- updated on 2026-12-09
