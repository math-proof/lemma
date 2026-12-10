import Mathlib
-- updated on 2026-12-10
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter3.Lemma_3_14
import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter3.TrigOrtho
open Finset Real Set MeasureTheory


/--
[summable_mul_of_summable_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma summable_mul_of_summable_sq
  {f g : ι → ℝ}
-- given
  (hf : Summable (fun j => f j ^ 2))
  (hg : Summable (fun j => g j ^ 2)) :
-- imply
  Summable (fun j => f j * g j) := by
-- proof
  apply Summable.of_norm_bounded (g := fun j => (f j ^ 2 + g j ^ 2) / 2)
  · exact (hf.add hg).div_const 2
  · intro j; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (f j), sq_abs (g j), sq_nonneg (|f j| - |g j|)]

/--
[tsum_inner_mul_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma tsum_inner_mul_le
  {f g : ι → ℝ}
-- given
  (hf : Summable (fun j => f j ^ 2))
  (hg : Summable (fun j => g j ^ 2))
  (hfg : Summable (fun j => f j * g j)) :
-- imply
  (∑' j, f j * g j) ^ 2 ≤ (∑' j, f j ^ 2) * (∑' j, g j ^ 2) := by
-- proof
  set A := ∑' j, f j ^ 2 with hA_def
  set B := ∑' j, f j * g j with hB_def
  set C := ∑' j, g j ^ 2 with hC_def
  have hA_nn : 0 ≤ A := tsum_nonneg (fun j => sq_nonneg _)
  have h_quad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    calc 0 ≤ ∑' j, (t * f j - g j) ^ 2 := tsum_nonneg (fun j => sq_nonneg _)
      _ = ∑' j, (t ^ 2 * f j ^ 2 + (g j ^ 2 - 2 * t * (f j * g j))) := by
        congr 1; ext j; ring
      _ = t ^ 2 * A + (C - 2 * t * B) := by
        rw [(hf.mul_left _).tsum_add (hg.sub (hfg.mul_left _)),
          tsum_mul_left, hg.tsum_sub (hfg.mul_left _), tsum_mul_left]
      _ = t ^ 2 * A - 2 * t * B + C := by ring
  suffices h : 0 ≤ A * C - B ^ 2 by linarith
  by_cases hA0 : A = 0
  ·
    have hB0 : B = 0 := by
      by_contra hB
      have := h_quad ((C + 1) / (2 * B))
      have : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp
      nlinarith [hA0]
    rw [hA0, hB0]; simp
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have key : ∀ t, 0 ≤ (t * A - B) ^ 2 + (A * C - B ^ 2) := by
      intro t; nlinarith [h_quad t]
    have h1 := key (B / A)
    have h2 : B / A * A = B := div_mul_cancel₀ B (ne_of_gt hA_pos)
    nlinarith [sq_nonneg (B / A * A - B)]

/--
[sobolevCoeff_succ_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolevCoeff_succ_ge
  {β : ℝ}
  {j : ℕ}
-- given
  (hβ : 0 < β) :
-- imply
  (j : ℝ) ^ β ≤ Chapter3.sobolevCoeff β (j + 1) := by
-- proof
  unfold Chapter3.sobolevCoeff
  split_ifs with h
  · apply rpow_le_rpow (Nat.cast_nonneg j) _ hβ.le
    push_cast; linarith
  · simp

/--
[sobolevCoeff_succ_ge_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolevCoeff_succ_ge_of_le
  {β : ℝ}
  {M j : ℕ}
-- given
  (hβ : 0 < β)
  (hj : M ≤ j) :
-- imply
  (M : ℝ) ^ β ≤ Chapter3.sobolevCoeff β (j + 1) := by
-- proof
  calc (M : ℝ) ^ β ≤ (j : ℝ) ^ β :=
      rpow_le_rpow (Nat.cast_nonneg M) (by exact_mod_cast hj) hβ.le
    _ ≤ Chapter3.sobolevCoeff β (j + 1) := sobolevCoeff_succ_ge (j := j) hβ

/--
[sobolevCoeff_succ_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolevCoeff_succ_pos
  {β : ℝ}
  {j : ℕ}
-- given
  (_hβ : 0 < β)
  (hj : 1 ≤ j) :
-- imply
  0 < Chapter3.sobolevCoeff β (j + 1) := by
-- proof
  unfold Chapter3.sobolevCoeff
  split_ifs
  · exact rpow_pos_of_pos (by exact_mod_cast show 0 < j + 1 by omega) _
  · simp only [Nat.add_sub_cancel]
    exact rpow_pos_of_pos (by exact_mod_cast show 0 < j by omega) _

/--
[sobolevCoeff_succ_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolevCoeff_succ_ne_zero
  {β : ℝ}
  {j : ℕ}
-- given
  (hβ : 0 < β)
  (hj : 1 ≤ j) :
-- imply
  Chapter3.sobolevCoeff β (j + 1) ≠ 0 :=
-- proof
  ne_of_gt (sobolevCoeff_succ_pos (j := j) hβ hj)

/--
[sobolev_weight_ge_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolev_weight_ge_one
  {β : ℝ}
  {j : ℕ}
-- given
  (hβ : 0 < β)
  (hj : 1 ≤ j) :
-- imply
  (1 : ℝ) ≤ (Chapter3.sobolevCoeff β (j + 1)) ^ 2 := by
-- proof
  have h1 : (1 : ℝ) ≤ (j : ℝ) ^ β := one_le_rpow (by exact_mod_cast hj) hβ.le
  have h2 := sobolevCoeff_succ_ge (j := j) hβ
  have h3 : (1 : ℝ) ≤ Chapter3.sobolevCoeff β (j + 1) := le_trans h1 h2
  nlinarith [sq_nonneg (Chapter3.sobolevCoeff β (j + 1) - 1)]

/--
[sobolev_weight_ge_rpow](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolev_weight_ge_rpow
  {β : ℝ}
  {M j : ℕ}
-- given
  (hβ : 0 < β)
  (hj : M ≤ j) :
-- imply
  (M : ℝ) ^ (2 * β) ≤ (Chapter3.sobolevCoeff β (j + 1)) ^ 2 := by
-- proof
  have hcoeff := sobolevCoeff_succ_ge_of_le hβ hj
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hcoeff_nn : (0 : ℝ) ≤ Chapter3.sobolevCoeff β (j + 1) :=
    le_trans (rpow_nonneg hM_nn _) hcoeff
  have hM_rpow_nn : (0 : ℝ) ≤ (M : ℝ) ^ β := rpow_nonneg hM_nn _
  calc (M : ℝ) ^ (2 * β)
      = ((M : ℝ) ^ β) ^ 2 := by
        rw [← rpow_natCast ((M : ℝ) ^ β) 2, ← rpow_mul hM_nn]
        norm_num; ring_nf
    _ ≤ (Chapter3.sobolevCoeff β (j + 1)) ^ 2 := by
      exact pow_le_pow_left₀ hM_rpow_nn hcoeff 2

/--
[summable_sq_of_sobolev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma summable_sq_of_sobolev
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hθ : θ ∈ SobolevEllipsoidInf β Q) :
-- imply
  Summable (fun j : ℕ => (θ j) ^ 2) := by
-- proof
  obtain ⟨hsum, _⟩ := hθ
  have hβ_pos : (0 : ℝ) < β := by linarith
  have h_tail : Summable (fun j : ℕ => (θ (j + 1)) ^ 2) := by
    have hsumshift : Summable (fun j =>
      (Chapter3.sobolevCoeff β (j + 1 + 1)) ^ 2 * (θ (j + 1)) ^ 2) :=
      hsum.comp_injective (fun a b h => by omega)
    exact Summable.of_nonneg_of_le (fun j => sq_nonneg _)
      (fun j => by
        nlinarith [sq_nonneg (θ (j + 1)),
          sobolev_weight_ge_one (j := j + 1) hβ_pos (by omega)])
      hsumshift
  exact (summable_nat_add_iff 1).mp h_tail

/--
[trigBasis_L2_orthonormal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
private lemma trigBasis_continuous
  {j : ℕ} :
  Continuous (Chapter3.trigBasis j) := by
  unfold Chapter3.trigBasis; split_ifs <;> fun_prop

private lemma trigBasis_L2_orthonormal
  {j k : ℕ}
  (hj : 0 < j)
  (hk : 0 < k) :
  ∫ x in Icc (0 : ℝ) 1, Chapter3.trigBasis j x * Chapter3.trigBasis k x = if j = k then 1 else 0 :=
  trigBasis_L2_orthonormal' hj hk

/--
[summable_of_sobolev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma summable_of_sobolev
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hθ : θ ∈ SobolevEllipsoidInf β Q) :
-- imply
  Summable θ := by
-- proof
  obtain ⟨hsum, _hle⟩ := hθ
  have hβ_pos : (0 : ℝ) < β := by linarith
  suffices h_tail : Summable (fun j : ℕ => θ (j + 1)) by
    exact (summable_nat_add_iff 1).mp h_tail
  have ha_pos : ∀ j : ℕ, 0 < Chapter3.sobolevCoeff β (j + 1 + 1) :=
    fun j => sobolevCoeff_succ_pos (j := j + 1) hβ_pos (by omega)
  have ha_ne : ∀ j : ℕ, Chapter3.sobolevCoeff β (j + 1 + 1) ≠ 0 :=
    fun j => ne_of_gt (ha_pos j)
  set f : ℕ → ℝ := fun j => Chapter3.sobolevCoeff β (j + 1 + 1) * |θ (j + 1)|
  set g : ℕ → ℝ := fun j => (Chapter3.sobolevCoeff β (j + 1 + 1))⁻¹
  have hfg_eq : (fun j => f j * g j) = (fun j => |θ (j + 1)|) := by
    ext j; simp only [f, g]
    rw [show Chapter3.sobolevCoeff β (j + 1 + 1) * |θ (j + 1)| *
      (Chapter3.sobolevCoeff β (j + 1 + 1))⁻¹ =
      |θ (j + 1)| * (Chapter3.sobolevCoeff β (j + 1 + 1) *
      (Chapter3.sobolevCoeff β (j + 1 + 1))⁻¹) from by ring]
    rw [mul_inv_cancel₀ (ha_ne j), mul_one]
  have hf_sq : Summable (fun j => f j ^ 2) := by
    have heq : (fun j => f j ^ 2) = (fun j =>
      (Chapter3.sobolevCoeff β (j + 1 + 1)) ^ 2 * (θ (j + 1)) ^ 2) := by
      ext j; simp only [f, mul_pow, sq_abs]
    rw [heq]
    exact hsum.comp_injective (fun a b h => by omega)
  have hg_sq : Summable (fun j => g j ^ 2) := by
    have h_pseries : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * β))) := by
      have : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * β))) :=
        Real.summable_nat_rpow.mpr (by linarith)
      have h_eq : (fun j : ℕ => ((j : ℝ) + 1) ^ (-(2 * β))) =
        (fun n : ℕ => (n : ℝ) ^ (-(2 * β))) ∘ (· + 1) := by
        ext j; simp [Function.comp, Nat.cast_succ]
      rw [h_eq]
      exact this.comp_injective (fun a b h => by omega)
    apply Summable.of_nonneg_of_le (fun j => sq_nonneg _) _ h_pseries
    intro j; simp only [g]
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hj1β_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ β := rpow_pos_of_pos hj1_pos _
    have h_ge := sobolevCoeff_succ_ge (j := j + 1) hβ_pos
    rw [show (↑(j + 1) : ℝ) = (j : ℝ) + 1 from by push_cast; ring] at h_ge
    calc (Chapter3.sobolevCoeff β (j + 1 + 1))⁻¹ ^ 2
        ≤ (((j : ℝ) + 1) ^ β)⁻¹ ^ 2 := by
          apply pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt (ha_pos j)))
          exact inv_anti₀ hj1β_pos h_ge
      _ = ((j : ℝ) + 1) ^ (-(2 * β)) := by
        rw [inv_pow, ← rpow_natCast (((j : ℝ) + 1) ^ β) 2,
          rpow_neg hj1_pos.le, ← rpow_mul hj1_pos.le]
        norm_num; ring_nf
  have hfg_sum := summable_mul_of_summable_sq hf_sq hg_sq
  have hfg_abs : Summable (fun j => |θ (j + 1)|) := by
    simpa [hfg_eq] using hfg_sum
  exact Summable.of_abs hfg_abs

/--
[summable_trigBasis_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma summable_trigBasis_mul
  {θ : ℕ → ℝ}
  {x : ℝ}
-- given
  (h_abs_sum : Summable θ) :
-- imply
  Summable (fun j : ℕ => θ j * Chapter3.trigBasis (j + 1) x) := by
-- proof
  apply Summable.of_norm_bounded (g := fun j => √2 * |θ j|)
  · exact h_abs_sum.abs.mul_left _
  · intro j
    simp only [Real.norm_eq_abs, abs_mul]
    calc |θ j| * |Chapter3.trigBasis (j + 1) x|
      ≤ |θ j| * √2 :=
        mul_le_mul_of_nonneg_left (Chapter3.trigBasis_bounded) (abs_nonneg _)
      _ = √2 * |θ j| := mul_comm _ _

/--
[tsum_sub_sum_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma tsum_sub_sum_range
  {f : ℕ → ℝ}
  {M : ℕ}
-- given
  (hf : Summable f) :
-- imply
  ∑' j, f j - ∑ j ∈ Finset.range M, f j = ∑' (j : ↑(Set.Ici M)), f ↑j := by
-- proof
  have h_shift : HasSum (fun n => f (n + M)) (∑' j, f j - ∑ j ∈ Finset.range M, f j) := by
    rw [hasSum_nat_add_iff M]
    convert hf.hasSum using 1
    abel
  have h1 : ∑' n, f (n + M) = ∑' j, f j - ∑ j ∈ Finset.range M, f j := h_shift.tsum_eq
  let equiv : ℕ ≃ ↑(Set.Ici M) :=
    { toFun := fun k => ⟨k + M, by simp [Set.mem_Ici]⟩
      invFun := fun j => (↑j : ℕ) - M
      left_inv := by intro k; simp
      right_inv := by intro j; ext; exact Nat.sub_add_cancel j.prop }
  have h2 : ∑' (j : ↑(Set.Ici M)), f ↑j = ∑' n, f (n + M) := by
    rw [← Equiv.tsum_eq equiv]; rfl
  linarith

/--
[integrand_tsum_sub_finsum_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma integrand_tsum_sub_finsum_sq
  {θ : ℕ → ℝ}
  {M : ℕ}
-- given
  (h_abs_sum : Summable θ) :
-- imply
  ∫ x in Icc (0 : ℝ) 1, (∑' j, θ j * Chapter3.trigBasis (j + 1) x - ∑ j ∈ Finset.range M, θ j * Chapter3.trigBasis (j + 1) x) ^ 2 = ∫ x in Icc (0 : ℝ) 1, (∑' (j : ↑(Set.Ici M)), θ ↑j * Chapter3.trigBasis (↑(↑j : ℕ) + 1) x) ^ 2 := by
-- proof
  congr 1
  ext x
  congr 1
  exact tsum_sub_sum_range (f := fun j => θ j * Chapter3.trigBasis (j + 1) x)
    (summable_trigBasis_mul h_abs_sum)

/--
[integral_sq_tsum_eq_double_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma integral_sq_tsum_eq_double_sum
  {θ : ℕ → ℝ}
  {M : ℕ}
-- given
  (h_sq_sum : Summable (fun j : ℕ => (θ j) ^ 2))
  (h_sum : Summable θ) :
-- imply
  ∫ x in Icc (0 : ℝ) 1, (∑' (j : ↑(Set.Ici M)), θ ↑j * Chapter3.trigBasis (↑(↑j : ℕ) + 1) x) ^ 2 = ∑' (j : ↑(Set.Ici M)), ∑' (k : ↑(Set.Ici M)), θ ↑j * θ ↑k * ∫ x in Icc (0 : ℝ) 1, Chapter3.trigBasis (↑(↑j : ℕ) + 1) x * Chapter3.trigBasis (↑(↑k : ℕ) + 1) x := by
-- proof
  let iciEquiv : ℕ ≃ ↑(Set.Ici M) :=
    { toFun := fun k => ⟨k + M, by simp [Set.mem_Ici]⟩
      invFun := fun j => (↑j : ℕ) - M
      left_inv := by intro k; simp
      right_inv := by intro j; ext; exact Nat.sub_add_cancel j.prop }
  have h_tsum_convert : ∀ (f : ℕ → ℝ),
    ∑' (j : ↑(Set.Ici M)), f ↑j = ∑' (k : ℕ), f (k + M) := by
    intro f; rw [← Equiv.tsum_eq iciEquiv]; rfl
  suffices h_rhs : ∑' (j : ↑(Ici M)), ∑' (k : ↑(Ici M)),
    θ ↑j * θ ↑k * ∫ x in Icc (0 : ℝ) 1,
      Chapter3.trigBasis (↑(↑j : ℕ) + 1) x * Chapter3.trigBasis (↑(↑k : ℕ) + 1) x =
    ∑' (j : ↑(Ici M)), (θ ↑j) ^ 2 by
    suffices h_lhs : ∫ x in Icc (0 : ℝ) 1,
      (∑' (j : ↑(Ici M)), θ ↑j * Chapter3.trigBasis (↑(↑j : ℕ) + 1) x) ^ 2 =
      ∑' (j : ↑(Ici M)), (θ ↑j) ^ 2 by
      rw [h_lhs, h_rhs]
    have h_integrand_eq : ∀ x : ℝ,
      ∑' (j : ↑(Ici M)), θ ↑j * Chapter3.trigBasis (↑j + 1) x =
      ∑' (k : ℕ), θ (k + M) * Chapter3.trigBasis (k + M + 1) x := by
      intro x; exact h_tsum_convert (fun j => θ j * Chapter3.trigBasis (j + 1) x)
    have h_int_rw : ∫ x in Icc (0 : ℝ) 1,
      (∑' (j : ↑(Ici M)), θ ↑j * Chapter3.trigBasis (↑j + 1) x) ^ 2 =
      ∫ x in Icc (0 : ℝ) 1,
      (∑' (k : ℕ), θ (k + M) * Chapter3.trigBasis (k + M + 1) x) ^ 2 := by
      congr 1; ext x; congr 1; exact h_integrand_eq x
    rw [h_int_rw]
    rw [h_tsum_convert (fun j => (θ j) ^ 2)]
    set a : ℕ → ℝ := fun k => θ (k + M) with ha_def
    have ha_sum : Summable a := h_sum.comp_injective (fun x y h => by omega)
    have ha_abs : Summable (fun k => |a k|) := ha_sum.abs
    have h_ptwise : ∀ x, Summable (fun k => a k * Chapter3.trigBasis (k + M + 1) x) := by
      intro x
      apply Summable.of_norm_bounded (g := fun k => √2 * |a k|)
      · exact ha_abs.mul_left _
      · intro k; simp only [Real.norm_eq_abs, abs_mul]
        calc |a k| * |Chapter3.trigBasis (k + M + 1) x|
          ≤ |a k| * √2 :=
            mul_le_mul_of_nonneg_left (Chapter3.trigBasis_bounded) (abs_nonneg _)
          _ = √2 * |a k| := mul_comm _ _
    set C := √2 * ∑' k, |a k| with hC_def
    have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg (fun k => abs_nonneg _))
    have h_ptwise_tendsto : ∀ x, Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x)
      Filter.atTop (nhds (∑' k, a k * Chapter3.trigBasis (k + M + 1) x)) := by
      intro x; exact (h_ptwise x).hasSum.tendsto_sum_nat
    have h_bound : ∀ N x, |∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x| ≤ C := by
      intro N x
      calc |∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x|
        ≤ ∑ k ∈ Finset.range N, |a k * Chapter3.trigBasis (k + M + 1) x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range N, (|a k| * |Chapter3.trigBasis (k + M + 1) x|) := by
          congr 1; ext k; exact abs_mul _ _
        _ ≤ ∑ k ∈ Finset.range N, (|a k| * √2) := by
          apply Finset.sum_le_sum; intro k _
          exact mul_le_mul_of_nonneg_left (Chapter3.trigBasis_bounded) (abs_nonneg _)
        _ = √2 * ∑ k ∈ Finset.range N, |a k| := by
          rw [Finset.sum_congr rfl (fun i _ => show |a i| * √2 = √2 * |a i| from mul_comm _ _)]
          rw [← Finset.mul_sum]
        _ ≤ √2 * ∑' k, |a k| := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          exact Summable.sum_le_tsum _ (fun k _ => abs_nonneg _) ha_abs
    have h_sq_tendsto : ∀ x, Filter.Tendsto
      (fun N => (∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2)
      Filter.atTop (nhds ((∑' k, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2)) := by
      intro x; exact (h_ptwise_tendsto x).pow 2
    have h_sq_bound : ∀ N x,
      (∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2 ≤ C ^ 2 := by
      intro N x
      have hle := h_bound N x
      have habs := abs_le.mp hle
      exact sq_le_sq' habs.1 habs.2
    have hC2_integrable : IntegrableOn (fun _ : ℝ => C ^ 2) (Icc 0 1) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h_DCT := tendsto_integral_of_dominated_convergence
      (fun _ : ℝ => C ^ 2)
      (fun N => ((continuous_finset_sum _ (fun k _ =>
        (trigBasis_continuous (j := k + M + 1)).const_mul _)).pow _).aestronglyMeasurable)
      hC2_integrable
      (fun N => by
        apply Filter.Eventually.of_forall; intro x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact h_sq_bound N x)
      (by apply Filter.Eventually.of_forall; intro x; exact h_sq_tendsto x)
    have h_fin_parseval : ∀ N, ∫ x in Icc (0 : ℝ) 1,
      (∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2 =
      ∑ k ∈ Finset.range N, a k ^ 2 := by
      intro N
      have h_expand : ∀ x, (∑ k ∈ Finset.range N, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2 =
        ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          (a k * a l * (Chapter3.trigBasis (k + M + 1) x * Chapter3.trigBasis (l + M + 1) x)) := by
        intro x; rw [sq, Finset.sum_mul]
        congr 1; ext k; rw [Finset.mul_sum]; congr 1; ext l; ring
      simp_rw [h_expand]
      have hint : ∀ k l, IntegrableOn
        (fun x => a k * a l * (Chapter3.trigBasis (k + M + 1) x * Chapter3.trigBasis (l + M + 1) x))
        (Icc (0:ℝ) 1) := by
        intro k l
        exact ContinuousOn.integrableOn_compact isCompact_Icc
          ((continuous_const.mul ((trigBasis_continuous (j := k + M + 1)).mul
            (trigBasis_continuous (j := l + M + 1)))).continuousOn)
      rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hint k l))]
      simp_rw [integral_finset_sum _ (fun l _ => hint _ l)]
      simp_rw [MeasureTheory.integral_const_mul,
        trigBasis_L2_orthonormal (Nat.succ_pos _) (Nat.succ_pos _)]
      simp_rw [show ∀ k l, k + M + 1 = l + M + 1 ↔ k = l from fun k l => by omega]
      apply Finset.sum_congr rfl; intro k hk
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, if_pos hk]
      ring
    have h_lim_lhs := h_DCT
    have h_lim_lhs' : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, a k ^ 2)
      Filter.atTop (nhds (∫ x in Icc (0 : ℝ) 1,
        (∑' k, a k * Chapter3.trigBasis (k + M + 1) x) ^ 2)) :=
      h_lim_lhs.congr (fun N => h_fin_parseval N)
    have h_lim_rhs : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, a k ^ 2)
      Filter.atTop (nhds (∑' k, a k ^ 2)) :=
      (h_sq_sum.comp_injective (fun x y h => by omega)).hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique h_lim_lhs' h_lim_rhs
  congr 1
  ext ⟨j, hj⟩
  conv_lhs =>
    arg 1; ext k
    rw [show ∫ x in Icc (0 : ℝ) 1,
      Chapter3.trigBasis ((⟨j, hj⟩ : ↑(Ici M)).val + 1) x *
      Chapter3.trigBasis (k.val + 1) x =
      if j = k.val then 1 else 0 from by
        rw [trigBasis_L2_orthonormal (Nat.succ_pos j) (Nat.succ_pos k.val)]
        simp only [Nat.succ_inj]]
  rw [tsum_eq_single ⟨j, hj⟩]
  · simp [sq]
  · intro ⟨k, hk⟩ hjk
    have hne : j ≠ k := fun h => hjk (Subtype.ext h.symm)
    simp [hne]

/--
[parseval_truncation_L2_error](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma parseval_truncation_L2_error
  {θ : ℕ → ℝ}
  {M : ℕ}
-- given
  (h_sq_sum : Summable (fun j : ℕ => (θ j) ^ 2))
  (h_abs_sum : Summable θ) :
-- imply
  ∫ x in Icc (0 : ℝ) 1, (∑' j, θ j * Chapter3.trigBasis (j + 1) x - ∑ j ∈ Finset.range M, θ j * Chapter3.trigBasis (j + 1) x) ^ 2 = ∑' (j : ↑(Set.Ici M)), (θ ↑j) ^ 2 := by
-- proof
  rw [integrand_tsum_sub_finsum_sq h_abs_sum]
  rw [integral_sq_tsum_eq_double_sum h_sq_sum h_abs_sum]
  congr 1
  ext ⟨j, hj⟩
  conv_lhs =>
    arg 1; ext k
    rw [show ∫ x in Icc (0 : ℝ) 1,
      Chapter3.trigBasis ((⟨j, hj⟩ : ↑(Set.Ici M)).val + 1) x *
      Chapter3.trigBasis (k.val + 1) x =
      if j = k.val then 1 else 0 from by
        rw [trigBasis_L2_orthonormal (Nat.succ_pos j) (Nat.succ_pos k.val)]
        simp only [Nat.succ_inj]]
  rw [tsum_eq_single ⟨j, hj⟩]
  · simp [sq]
  · intro ⟨k, hk⟩ hjk
    have hne : j ≠ k := fun h => hjk (Subtype.ext h.symm)
    simp [hne]

/--
[approx_error_sobolev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma approx_error_sobolev
  {M : ℕ}
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hM : 0 < M)
  (hθ : θ ∈ SobolevEllipsoidInf β Q) :
-- imply
  ∑' (j : ↑(Set.Ici M)), (θ ↑j) ^ 2 ≤ Q * (M : ℝ) ^ (-(2 * β)) := by
-- proof
  obtain ⟨hsum, hle⟩ := hθ
  have hβ_pos : (0 : ℝ) < β := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMinv_pos : (0 : ℝ) < (M : ℝ) ^ (-(2 * β)) := rpow_pos_of_pos hM_pos _
  have hsq_sum := summable_sq_of_sobolev hβ ⟨hsum, hle⟩
  have h_term : ∀ (j : ↑(Set.Ici M)),
    (θ ↑j) ^ 2 ≤ (M : ℝ) ^ (-(2 * β)) *
      ((Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ 2 * (θ ↑j) ^ 2) := by
    intro ⟨j, hj⟩
    simp only [Set.mem_Ici] at hj
    suffices h1 : 1 ≤ (M : ℝ) ^ (-(2 * β)) *
      (Chapter3.sobolevCoeff β (j + 1)) ^ 2 by
      nlinarith [sq_nonneg (θ j)]
    rw [rpow_neg hM_pos.le, inv_mul_eq_div,
      le_div_iff₀ (rpow_pos_of_pos hM_pos _)]
    simp only [one_mul]
    exact sobolev_weight_ge_rpow (M := M) (j := j) hβ_pos hj
  calc ∑' (j : ↑(Set.Ici M)), (θ ↑j) ^ 2
    _ ≤ ∑' (j : ↑(Set.Ici M)), (M : ℝ) ^ (-(2 * β)) *
      ((Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ 2 * (θ ↑j) ^ 2) :=
      Summable.tsum_le_tsum h_term (hsq_sum.subtype _)
        ((Summable.mul_left _ hsum).subtype _)
    _ = (M : ℝ) ^ (-(2 * β)) *
      ∑' (j : ↑(Set.Ici M)),
        ((Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ 2 * (θ ↑j) ^ 2) :=
      tsum_mul_left
    _ ≤ (M : ℝ) ^ (-(2 * β)) *
      ∑' j : ℕ, (Chapter3.sobolevCoeff β (j + 1)) ^ 2 * (θ j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hMinv_pos.le
      exact Summable.tsum_subtype_le _ _
        (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum
    _ ≤ (M : ℝ) ^ (-(2 * β)) * Q :=
      mul_le_mul_of_nonneg_left hle hMinv_pos.le
    _ = Q * (M : ℝ) ^ (-(2 * β)) := mul_comm ..

/--
[Q_nonneg_of_sobolev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma Q_nonneg_of_sobolev
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hθ : θ ∈ SobolevEllipsoidInf β Q) :
-- imply
  0 ≤ Q := by
-- proof
  obtain ⟨hsum, hle⟩ := hθ
  calc (0 : ℝ) ≤ ∑' j : ℕ, (Chapter3.sobolevCoeff β (j + 1)) ^ 2 * (θ j) ^ 2 :=
    tsum_nonneg (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ ≤ Q := hle

/--
[tail_abs_sum_sq_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma tail_abs_sum_sq_le
  {M : ℕ}
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hM : 0 < M)
  (hθ : θ ∈ SobolevEllipsoidInf β Q)
  (h_inv_sum : Summable (fun j : ℕ => if Chapter3.sobolevCoeff β (j + 1) = 0 then 0 else (Chapter3.sobolevCoeff β (j + 1)) ^ (-(2 : ℝ)))) :
-- imply
  (∑' (j : ↑(Set.Ici M)), |θ ↑j|) ^ 2 ≤ Q * ∑' (j : ↑(Set.Ici M)), (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0 else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) := by
-- proof
  obtain ⟨hsum, hle⟩ := hθ
  have hβ_pos : (0 : ℝ) < β := by linarith
  have ha_pos : ∀ (j : ↑(Set.Ici M)), 0 < Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) := by
    intro ⟨j, hj⟩
    simp only [Set.mem_Ici] at hj
    exact sobolevCoeff_succ_pos (j := j) hβ_pos (by omega)
  have ha_ne : ∀ (j : ↑(Set.Ici M)), Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) ≠ 0 :=
    fun j => ne_of_gt (ha_pos j)
  set f' : ↑(Set.Ici M) → ℝ := fun j => Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) * |θ ↑j|
  set g' : ↑(Set.Ici M) → ℝ := fun j => (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1))⁻¹
  have hfg_eq : (fun j : ↑(Set.Ici M) => f' j * g' j) =
    (fun j : ↑(Set.Ici M) => |θ ↑j|) := by
    ext j; simp only [f', g']
    rw [show Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) * |θ ↑j| *
      (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1))⁻¹ =
      Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) * |θ ↑j| /
      Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) from by ring]
    rw [div_eq_iff (ha_ne j), mul_comm]
  have hf_sq_eq : (fun j : ↑(Set.Ici M) => f' j ^ 2) =
    (fun j : ↑(Set.Ici M) =>
      Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) ^ 2 * (θ ↑j) ^ 2) := by
    ext j; simp only [f', mul_pow, sq_abs]
  have hg_sq_eq : (fun j : ↑(Set.Ici M) => g' j ^ 2) =
    (fun j : ↑(Set.Ici M) =>
      if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
      else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) := by
    ext j; simp only [g', if_neg (ha_ne j)]
    rw [inv_pow, ← rpow_natCast _ 2, rpow_neg (le_of_lt (ha_pos j))]
    norm_cast
  have hf_sq_sum : Summable (fun j : ↑(Set.Ici M) => f' j ^ 2) := by
    rw [hf_sq_eq]; exact hsum.subtype _
  have hg_sq_sum : Summable (fun j : ↑(Set.Ici M) => g' j ^ 2) := by
    rw [hg_sq_eq]; exact h_inv_sum.subtype _
  have hfg_sum : Summable (fun j : ↑(Set.Ici M) => f' j * g' j) :=
    summable_mul_of_summable_sq hf_sq_sum hg_sq_sum
  have hCS := tsum_inner_mul_le hf_sq_sum hg_sq_sum hfg_sum
  rw [hfg_eq, hf_sq_eq, hg_sq_eq] at hCS
  have h_sub_le : ∑' (j : ↑(Set.Ici M)),
    Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) ^ 2 * (θ ↑j) ^ 2 ≤ Q :=
    le_trans (Summable.tsum_subtype_le _ _
      (fun j => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum) hle
  calc (∑' (j : ↑(Set.Ici M)), |θ ↑j|) ^ 2
    _ ≤ (∑' j : ↑(Set.Ici M),
      Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) ^ 2 * (θ ↑j) ^ 2) *
      (∑' j : ↑(Set.Ici M),
        if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
        else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) := hCS
    _ ≤ Q * ∑' j : ↑(Set.Ici M),
      if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
      else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right h_sub_le
      apply tsum_nonneg; intro j
      split_ifs <;> [exact le_refl 0; exact rpow_nonneg (le_of_lt (ha_pos j)) _]

/--
[tsum_Ici_eq_tsum_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma tsum_Ici_eq_tsum_add
  {f : ℕ → ℝ}
  {n : ℕ} :
-- imply
  ∑' (j : ↑(Set.Ici n)), f (↑j : ℕ) = ∑' (k : ℕ), f (k + n) := by
-- proof
  rw [← Equiv.tsum_eq (iciEquivNat n)]; rfl

/--
[finite_sum_le_integral_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma finite_sum_le_integral_bound
  {n N : ℕ}
  {p : ℝ}
-- given
  (hp : 1 < p)
  (hn : 1 ≤ n) :
-- imply
  ∑ k ∈ Finset.range N, ((k + n + 1 : ℕ) : ℝ) ^ (-p) ≤ (n : ℝ) ^ (1 - p) / (p - 1) := by
-- proof
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc (n : ℝ) ((n : ℝ) + (N : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hn' hx.1) hxy (by linarith)
  have h_sum_le_int := AntitoneOn.sum_le_integral hanti
  have h_eq : ∀ k ∈ Finset.range N,
    ((k + n + 1 : ℕ) : ℝ) ^ (-p) = ((n : ℝ) + ↑(k + 1)) ^ (-p) := by
    intro k _; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl h_eq]
  calc ∑ k ∈ Finset.range N, ((n : ℝ) + ↑(k + 1)) ^ (-p)
    ≤ ∫ x in (n : ℝ)..(n : ℝ) + (N : ℝ), x ^ (-p) := h_sum_le_int
    _ ≤ ∫ x in Set.Ioi (n : ℝ), x ^ (-p) := by
      rw [show (n : ℝ) + (N : ℝ) = ((n + N : ℕ) : ℝ) from by push_cast; ring]
      rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_add_right n N)]
      apply MeasureTheory.setIntegral_mono_set
      · exact integrableOn_Ioi_rpow_of_lt (by linarith) hn'
      · apply Filter.eventually_of_mem (MeasureTheory.self_mem_ae_restrict measurableSet_Ioi)
        intro x hx; exact Real.rpow_nonneg (le_of_lt (lt_trans hn' hx)) _
      · exact Filter.Eventually.of_forall (fun x hx => Set.Ioc_subset_Ioi_self hx)
    _ = (n : ℝ) ^ (1 - p) / (p - 1) := by
      have h := integral_Ioi_rpow_of_lt (a := -p) (by linarith) (c := (n : ℝ)) hn'
      rw [h, show (-p + 1 : ℝ) = 1 - p from by ring, neg_div, ← div_neg,
        show -(1 - p : ℝ) = p - 1 from by ring]

/--
[summable_shifted_rpow_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma summable_shifted_rpow_neg
  {n : ℕ}
  {p : ℝ}
-- given
  (hp : 1 < p) :
-- imply
  Summable (fun k : ℕ => ((k + n : ℕ) : ℝ) ^ (-p)) := by
-- proof
  have h : Summable (fun j : ℕ => ((j : ℝ)) ^ (-p)) := Real.summable_nat_rpow.mpr (by linarith)
  exact h.comp_injective (fun a b hab => by omega)

/--
[sobolev_inv_weight_tail_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma sobolev_inv_weight_tail_bound
  {n : ℕ}
  {β : ℝ}
-- given
  (hβ : 1/2 < β)
  (hn : 0 < n) :
-- imply
  ∑' (j : ↑(Set.Ici n)), (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0 else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) ≤ 2 * β / (2 * β - 1) * (n : ℝ) ^ (1 - 2 * β) := by
-- proof
  have hβ_pos : (0 : ℝ) < β := by linarith
  have h2β : 1 < 2 * β := by linarith
  have h_term_bound : ∀ (j : ↑(Set.Ici n)),
    (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
      else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) ≤
    ((↑j : ℕ) : ℝ) ^ (-(2 * β)) := by
    intro ⟨j, hj⟩
    simp only [Set.mem_Ici] at hj
    have hj1 : 1 ≤ j := by omega
    have h_ne : Chapter3.sobolevCoeff β (j + 1) ≠ 0 :=
      sobolevCoeff_succ_ne_zero (j := j) hβ_pos hj1
    simp only [h_ne, ite_false]
    have h_ge := sobolevCoeff_succ_ge (j := j) hβ_pos
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast show 0 < j by omega
    have hj_rpow_pos : (0 : ℝ) < (j : ℝ) ^ β := rpow_pos_of_pos hj_pos _
    have h_coeff_pos := sobolevCoeff_succ_pos (j := j) hβ_pos hj1
    have : (Chapter3.sobolevCoeff β (j + 1)) ^ (-(2 : ℝ)) ≤ ((j : ℝ) ^ β) ^ (-(2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos hj_rpow_pos h_ge (by norm_num)
    calc (Chapter3.sobolevCoeff β (j + 1)) ^ (-(2 : ℝ))
      ≤ ((j : ℝ) ^ β) ^ (-(2 : ℝ)) := this
      _ = (j : ℝ) ^ (-(2 * β)) := by
        rw [← Real.rpow_mul (le_of_lt hj_pos)]
        congr 1; ring
  have h_rpow_bound : ∑' (j : ↑(Set.Ici n)), ((↑j : ℕ) : ℝ) ^ (-(2 * β)) ≤
    2 * β / (2 * β - 1) * (n : ℝ) ^ (1 - 2 * β) := by
    have h_tsum_eq : ∑' (j : ↑(Set.Ici n)), ((↑j : ℕ) : ℝ) ^ (-(2 * β)) =
        ∑' (k : ℕ), ((k + n : ℕ) : ℝ) ^ (-(2 * β)) := by
      let e : ℕ ≃ ↑(Set.Ici n) :=
        { toFun := fun k => ⟨k + n, by simp [Set.mem_Ici]⟩
          invFun := fun j => (↑j : ℕ) - n
          left_inv := fun k => by simp [Nat.add_sub_cancel_left]
          right_inv := fun j => by
            have hj : (n : ℕ) ≤ ↑j := j.prop
            apply Subtype.ext
            simp only [Nat.sub_add_cancel hj] }
      exact (e.tsum_eq (fun j : ↑(Set.Ici n) => ((↑j : ℕ) : ℝ) ^ (-(2 * β)))).symm
    rw [h_tsum_eq]
    have hsum_shift : Summable (fun k : ℕ => ((k + n : ℕ) : ℝ) ^ (-(2 * β))) :=
      summable_shifted_rpow_neg (n := n) h2β
    rw [hsum_shift.tsum_eq_zero_add]
    simp only [Nat.zero_add]
    have h_eq : (fun k : ℕ => ((k + 1 + n : ℕ) : ℝ) ^ (-(2 * β))) =
      (fun k : ℕ => ((k + n + 1 : ℕ) : ℝ) ^ (-(2 * β))) := by
      ext k; congr 1; push_cast; ring
    rw [h_eq]
    have h_tail : ∑' (k : ℕ), ((k + n + 1 : ℕ) : ℝ) ^ (-(2 * β)) ≤
      (n : ℝ) ^ (1 - 2 * β) / (2 * β - 1) := by
      apply Real.tsum_le_of_sum_le
      · intro k; exact Real.rpow_nonneg (by positivity) _
      · intro u
        obtain ⟨M, hM⟩ : ∃ M : ℕ, u ⊆ Finset.range M :=
          ⟨u.sup id + 1, fun x hx => by
            simp only [Finset.mem_range]
            exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
        calc ∑ k ∈ u, ((k + n + 1 : ℕ) : ℝ) ^ (-(2 * β))
            ≤ ∑ k ∈ Finset.range M, ((k + n + 1 : ℕ) : ℝ) ^ (-(2 * β)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hM
              intro k _ _; exact Real.rpow_nonneg (by positivity) _
          _ ≤ (n : ℝ) ^ (1 - 2 * β) / (2 * β - 1) :=
            finite_sum_le_integral_bound (n := n) (N := M) (p := 2 * β) h2β (by omega)
    have h_npow : (n : ℝ) ^ (-(2 * β)) ≤ (n : ℝ) ^ (1 - 2 * β) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have h_split : 2 * β / (2 * β - 1) * (n : ℝ) ^ (1 - 2 * β) =
      (n : ℝ) ^ (1 - 2 * β) + (n : ℝ) ^ (1 - 2 * β) / (2 * β - 1) := by
      have h2β_ne : (2 : ℝ) * β - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  calc ∑' (j : ↑(Set.Ici n)),
    (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
      else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ)))
      ≤ ∑' (j : ↑(Set.Ici n)), ((↑j : ℕ) : ℝ) ^ (-(2 * β)) := by
        have h_rpow_sum : Summable (fun (i : ↑(Set.Ici n)) => ((↑i : ℕ) : ℝ) ^ (-(2 * β))) :=
          (Real.summable_nat_rpow.mpr (show -(2 * β) < -1 by linarith)).subtype _
        have h_ite_nonneg : ∀ (j : ↑(Set.Ici n)),
            0 ≤ (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
              else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ))) := by
          intro j
          by_cases h : Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0
          · simp only [h, if_pos, le_refl]
          · simp only [h, if_false]
            exact Real.rpow_nonneg
              (le_of_lt (sobolevCoeff_succ_pos (j := ↑j) (by linarith) (le_trans hn j.2))) _
        have h_ite_sum : Summable (fun (j : ↑(Set.Ici n)) =>
            (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
              else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ)))) :=
          Summable.of_nonneg_of_le h_ite_nonneg h_term_bound h_rpow_sum
        exact Summable.tsum_le_tsum h_term_bound h_ite_sum h_rpow_sum
    _ ≤ 2 * β / (2 * β - 1) * (n : ℝ) ^ (1 - 2 * β) := h_rpow_bound

/--
[approx_error_sobolev_empirical_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma approx_error_sobolev_empirical_bound
  {n : ℕ}
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hn : 0 < n)
  (hθ : θ ∈ SobolevEllipsoidInf β Q)
  (h_inv_sum : Summable (fun j : ℕ => if Chapter3.sobolevCoeff β (j + 1) = 0 then 0 else (Chapter3.sobolevCoeff β (j + 1)) ^ (-(2 : ℝ)))) :
-- imply
  2 * (n : ℝ) * (∑' (j : ↑(Set.Ici n)), |θ ↑j|) ^ 2 ≤ 4 * β / (2 * β - 1) * Q * (n : ℝ) ^ (2 - 2 * β) := by
-- proof
  have hCS := tail_abs_sum_sq_le hβ hn hθ h_inv_sum
  have hTail := sobolev_inv_weight_tail_bound hβ hn
  have hQ := Q_nonneg_of_sobolev hθ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  calc 2 * (n : ℝ) * (∑' (j : ↑(Set.Ici n)), |θ ↑j|) ^ 2
    _ ≤ 2 * (n : ℝ) * (Q * ∑' (j : ↑(Set.Ici n)),
      (if Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1) = 0 then 0
        else (Chapter3.sobolevCoeff β (↑(↑j : ℕ) + 1)) ^ (-(2 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hCS (by positivity)
    _ ≤ 2 * (n : ℝ) * (Q * (2 * β / (2 * β - 1) * (n : ℝ) ^ (1 - 2 * β))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hTail hQ
    _ = 4 * β / (2 * β - 1) * Q * (n : ℝ) ^ (2 - 2 * β) := by
      rw [show (2 : ℝ) - 2 * β = 1 + (1 - 2 * β) from by ring]
      rw [Real.rpow_add (by positivity : (0 : ℝ) < ↑n), rpow_one]
      ring

/--
[lemma_3_14](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter3/Lemma_3_14.lean)
-/
@[path]
private lemma lemma_3_14
  {n : ℕ}
  {β Q : ℝ}
  {θ : ℕ → ℝ}
-- given
  (hβ : 1/2 < β)
  (hn : 0 < n)
  (hθ : θ ∈ SobolevEllipsoidInf β Q)
  (h_inv_sum : Summable (fun j : ℕ => if Chapter3.sobolevCoeff β (j + 1) = 0 then 0 else (Chapter3.sobolevCoeff β (j + 1)) ^ (-(2 : ℝ)))) :
-- imply
  (∑' (j : ↑(Set.Ici n)), (θ ↑j) ^ 2 ≤ Q * (n : ℝ) ^ (-(2 * β))) ∧ (2 * (n : ℝ) * (∑' (j : ↑(Set.Ici n)), |θ ↑j|) ^ 2 ≤ 4 * β / (2 * β - 1) * Q * (n : ℝ) ^ (2 - 2 * β)) :=
-- proof
  ⟨approx_error_sobolev hβ hn hθ,
    approx_error_sobolev_empirical_bound hβ hn hθ h_inv_sum⟩


-- created on 2026-10-23
