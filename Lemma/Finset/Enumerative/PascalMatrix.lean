module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.PascalMatrix
open scoped BigOperators Topology
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[colHas](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma main (j : ℕ) (x : ℝ) (hx : ‖x‖ < 1) :
  HasSum (fun i => (pascalEntry i j : ℝ) * x ^ i)
    (x ^ j / (1 - x) ^ (j + 1)) := by
  have hpre : ∑ i ∈ Finset.range j, (pascalEntry i j : ℝ) * x ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      unfold pascalEntry
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  have hcongr : (fun m => (pascalEntry (m + j) j : ℝ) * x ^ (m + j))
    = fun m => x ^ j * ((((m + j).choose j : ℕ) : ℝ) * x ^ m) :=
    funext fun m => by unfold pascalEntry; rw [pow_add]; ring
  have hshift : HasSum (fun m => (pascalEntry (m + j) j : ℝ) * x ^ (m + j))
    (x ^ j * (1 / (1 - x) ^ (j + 1))) := by
    rw [hcongr]
    exact (hasSum_choose_mul_geometric_of_norm_lt_one j hx).mul_left _
  rw [div_eq_mul_one_div]
  simpa [hpre] using
    (hasSum_nat_add_iff (f := fun i => (pascalEntry i j : ℝ) * x ^ i) j).mp hshift


/--
[colHas](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.colHas := @_root_.main


/--
[pascalAlpha_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma pascalAlpha_eq_path
  {j : ℕ}
  {x : ℝ}
-- given
  (hx : |x| < 1) :
-- imply
  pascalAlpha j x = x ^ j / (1 - x) ^ (j + 1) := by
-- proof
  unfold pascalAlpha
  exact (main j x (by rwa [Real.norm_eq_abs])).tsum_eq


/--
[pascalAlpha_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.pascalAlpha_eq := @_root_.pascalAlpha_eq_path


/--
[masterSumm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma masterSumm_path (x : ℝ) (hx : |x| < 1 / 2) :
  Summable (fun p : ℕ × ℕ => (pascalEntry p.1 p.2 : ℝ) * x ^ p.1) := by
  set c : ℝ := (1 + 2 * |x|) / 2 with hc
  have hxnonneg : 0 ≤ |x| := abs_nonneg x
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hc1 : c < 1 := by rw [hc]; linarith
  have h2xc : 2 * |x| ≤ c ^ 2 := by rw [hc]; nlinarith [hx, hxnonneg]
  have hsumc : Summable (fun i : ℕ => c ^ i) :=
    summable_geometric_of_norm_lt_one
      (by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1)
  have hnormsum : Summable (fun i : ℕ => ‖c ^ i‖) := by
    simpa [norm_pow, Real.norm_eq_abs, abs_of_nonneg hc0] using hsumc
  have hprod : Summable (fun p : ℕ × ℕ => c ^ p.1 * c ^ p.2) :=
    summable_mul_of_summable_norm hnormsum hnormsum
  have hle : ∀ p : ℕ × ℕ,
    ‖(pascalEntry p.1 p.2 : ℝ) * x ^ p.1‖ ≤ c ^ p.1 * c ^ p.2 := by
    intro ⟨i, j⟩
    change ‖(pascalEntry i j : ℝ) * x ^ i‖ ≤ c ^ i * c ^ j
    have hCnonneg : 0 ≤ ((Nat.choose i j : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [pascalEntry, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg hCnonneg]
    by_cases hj : j ≤ i
    · have hC2 : ((Nat.choose i j : ℕ) : ℝ) ≤ (2 : ℝ) ^ i := by
      exact_mod_cast Nat.choose_le_two_pow _ _
      calc ((Nat.choose i j : ℕ) : ℝ) * |x| ^ i
        ≤ (2 * |x|) ^ i := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hC2 (pow_nonneg hxnonneg _)
        _ ≤ (c ^ 2) ^ i := pow_le_pow_left₀ (by positivity) h2xc _
        _ ≤ c ^ i * c ^ j := by
          rwa [← pow_mul, show 2 * i = i + i by omega, pow_add]
            (pow_le_pow_of_le_one hc0 (le_of_lt hc1) hj) (pow_nonneg hc0 _)
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj), Nat.cast_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hc0 _) (pow_nonneg hc0 _)
  exact Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _) hle hprod)


/--
[masterSumm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.masterSumm := @_root_.masterSumm_path


/--
[tsum_pascalAlpha_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma tsum_pascalAlpha_eq_path
  {x : ℝ}
-- given
  (hx : |x| < 1 / 2) :
-- imply
  (∑' j, pascalAlpha j x) = (∑' j, ∑' i, (pascalEntry i j : ℝ) * x ^ i) ∧
    (∑' j, pascalAlpha j x) = ∑' j, x ^ j / (1 - x) ^ (j + 1) :=
-- proof
⟨rfl, tsum_congr fun j => pascalAlpha_eq_path j x (by linarith)⟩


/--
[tsum_pascalAlpha_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.tsum_pascalAlpha_eq := @_root_.tsum_pascalAlpha_eq_path


/--
[rowSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma rowSum_path (i : ℕ) :
  (∑ j ∈ Finset.range (i + 1), (pascalEntry i j : ℝ)) = (2 : ℝ) ^ i := by
  unfold pascalEntry
  rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_two]


/--
[rowSum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.rowSum := @_root_.rowSum_path


/--
[rowTsum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma rowTsum_path (i : ℕ) (x : ℝ) :
  (∑' j, (pascalEntry i j : ℝ) * x ^ i) = x ^ i * 2 ^ i := by
  have hsupp : ∀ j ∉ Finset.range (i + 1), (pascalEntry i j : ℝ) * x ^ i = 0 :=
    fun j hj => by
      unfold pascalEntry
      rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hj; omega),
        Nat.cast_zero, zero_mul]
  rw [(hasSum_sum_of_ne_finset_zero hsupp).tsum_eq, ← Finset.sum_mul, rowSum_path]; ring


/--
[rowTsum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.rowTsum := @_root_.rowTsum_path


/--
[abs_two_mul_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma abs_two_mul_lt_one_path (x : ℝ) (hx : |x| < 1 / 2) :
  |2 * x| < 1 := by
  rw [abs_mul, abs_of_nonneg (by linarith)]; linarith


/--
[abs_two_mul_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.abs_two_mul_lt_one := @_root_.abs_two_mul_lt_one_path


/--
[abs_div_one_sub_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma abs_div_one_sub_lt_one_path (x : ℝ) (hx : |x| < 1 / 2) :
  |x / (1 - x)| < 1 := by
  have hb := abs_lt.mp hx
  have h1x : (0 : ℝ) < 1 - x := by linarith [hb.2]
  rw [abs_div, abs_of_pos h1x, div_lt_one h1x]; linarith [hx, hb.2]


/--
[abs_div_one_sub_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.abs_div_one_sub_lt_one := @_root_.abs_div_one_sub_lt_one_path


/--
[tsum_pascalEntry_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma tsum_pascalEntry_comm_path
  {x : ℝ}
-- given
  (hx : |x| < 1 / 2) :
-- imply
  (∑' j, ∑' i, (pascalEntry i j : ℝ) * x ^ i) =
    (∑' i, ∑' j, (pascalEntry i j : ℝ) * x ^ i) ∧
    (∑' i, ∑' j, (pascalEntry i j : ℝ) * x ^ i) =
    (1 / (1 - x)) * (∑' j, (x / (1 - x)) ^ j) := by
-- proof
  refine ⟨Summable.tsum_comm (masterSumm_path x hx), ?_⟩
  have hLHS : (∑' i, x ^ i * 2 ^ i) = (1 - 2 * x)⁻¹ := by
    rw [tsum_congr (fun i => (by ring : x ^ i * (2 : ℝ) ^ i = (2 * x) ^ i)),
      tsum_geometric_of_abs_lt_one (abs_two_mul_lt_one_path x hx)]
  have hRHS : (∑' j, (x / (1 - x)) ^ j) = (1 - x / (1 - x))⁻¹ :=
    tsum_geometric_of_abs_lt_one (abs_div_one_sub_lt_one_path x hx)
  have h1x_ne : (1 : ℝ) - x ≠ 0 := ne_of_gt (by have hb := abs_lt.mp hx; linarith)
  have hmul : ((1 : ℝ) - x) * (1 - x / (1 - x)) = 1 - 2 * x := by
    rw [mul_comm ((1 : ℝ) - x), sub_mul, one_mul, div_mul_cancel₀ _ h1x_ne]; ring
  rw [tsum_congr (fun i => rowTsum_path i x), hLHS, hRHS, one_div, ← mul_inv, hmul]


/--
[tsum_pascalEntry_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.tsum_pascalEntry_comm := @_root_.tsum_pascalEntry_comm_path


/--
[tsum_pascalEntry_row](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma tsum_pascalEntry_row_path
  {x : ℝ}
-- given
  (hx : |x| < 1 / 2) :
-- imply
  (∑' i, x ^ i * Finset.sum (Finset.range (i + 1))
    (fun j => (pascalEntry i j : ℝ))) = 1 / (1 - 2 * x) := by
-- proof
  have hrow : ∀ i : ℕ, x ^ i * (Finset.sum (Finset.range (i + 1))
    fun j => (pascalEntry i j : ℝ)) = (2 * x) ^ i := by
    intro i; rw [rowSum_path]; ring
  rw [tsum_congr hrow,
    tsum_geometric_of_abs_lt_one (abs_two_mul_lt_one_path x hx), inv_eq_one_div]


/--
[tsum_pascalEntry_row](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
public abbrev MetaMathlibExt.tsum_pascalEntry_row := @_root_.tsum_pascalEntry_row_path


/--
[tsum_pascalAlpha_eq_geometric](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/PascalMatrix.lean)
-/
@[path]
private lemma tsum_pascalAlpha_eq_geometric_path
  {x : ℝ}
-- given
  (hx : |x| < 1 / 2) :
-- imply
  (∑' j, pascalAlpha j x) = (∑' i, (2 * x) ^ i) ∧
    (∑' i, (2 * x) ^ i) = 1 / (1 - 2 * x) := by
-- proof
  constructor
  · rw [(tsum_pascalAlpha_eq_path x hx).1, (tsum_pascalEntry_comm_path x hx).1]
    exact tsum_congr fun i => by rw [rowTsum_path]; ring
  · rw [tsum_geometric_of_abs_lt_one (abs_two_mul_lt_one_path x hx), inv_eq_one_div]


-- created on 2026-10-20
-- updated on 2026-12-30