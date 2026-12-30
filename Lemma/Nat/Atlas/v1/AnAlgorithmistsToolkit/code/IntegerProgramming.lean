module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.IntegerProgramming
open Matrix Finset InnerProductSpace IntegerProgramming
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[layerSpacingBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {m : ℕ}
-- given
  (hm : 0 < m) :
-- imply
  0 < layerSpacingBound m := by
-- proof
  unfold layerSpacingBound
  apply mul_pos
  · exact Real.rpow_pos_of_pos (by norm_num : (2:ℝ) > 0) _
  · apply div_pos (by norm_num : (0:ℝ) < 2)
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)


/--
[layerSpacingBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
public abbrev IntegerProgramming.layerSpacingBound_pos := @_root_.main


/--
[layerCountBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma layerCountBound_pos_path
  {n : ℕ} :
-- imply
  ∀ k, 0 < layerCountBound k := by
-- proof
  intro k; unfold layerCountBound; split <;> omega


/--
[layerCountBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
public abbrev IntegerProgramming.layerCountBound_pos := @_root_.layerCountBound_pos_path


/--
[lenstraBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma lenstraBound_pos_path
  {n : ℕ} :
-- imply
  ∀ n, 0 < lenstraBound n := by
-- proof
  intro n
  induction n with
  | zero => simp [lenstraBound]
  | succ n ih =>
    unfold lenstraBound
    exact Nat.mul_pos (layerCountBound_pos_path _) ih


/--
[lenstraBound_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
public abbrev IntegerProgramming.lenstraBound_pos := @_root_.lenstraBound_pos_path


/--
[layerCountBound_ge_ceil_ratio](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma layerCountBound_ge_ceil_ratio_path
  {n : ℕ}
  {k : ℕ}
-- given
  (hk : 0 < k) :
-- imply
  (layerCountBound k : ℝ) ≥ 2 * fritzJohnRadius k / layerSpacingBound k := by
-- proof
  unfold layerCountBound
  simp [show k ≠ 0 from Nat.pos_iff_ne_zero.mp hk]
  have h1 : 2 * fritzJohnRadius k / layerSpacingBound k ≤
    (↑⌈2 * fritzJohnRadius k / layerSpacingBound k⌉₊ : ℝ) := Nat.le_ceil _
  linarith


/--
[layerCountBound_ge_ceil_ratio](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
public abbrev IntegerProgramming.layerCountBound_ge_ceil_ratio := @_root_.layerCountBound_ge_ceil_ratio_path


/--
[candidateBox_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma candidateBox_card_path
  {n : ℕ}
  {n : ℕ} :
-- imply
  (candidateBox n).card = (2 * lenstraBound n + 1) ^ n := by
-- proof
  unfold candidateBox
  rw [Fintype.card_piFinset_const]
  congr 1; simp [Int.card_Icc]; omega


/--
[candidateBox_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
public abbrev IntegerProgramming.candidateBox_card := @_root_.candidateBox_card_path


/--
[layerCountBound_le_lenstraBound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/IntegerProgramming.lean)
-/
@[path]
private lemma layerCountBound_le_lenstraBound_path
  {n : ℕ}
  {k n : ℕ}
-- given
  (hk : k ≤ n) :
-- imply
  layerCountBound k ≤ lenstraBound n := by
-- proof
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this
    simp [layerCountBound, lenstraBound]
  | succ n ih =>
    simp only [lenstraBound]
    by_cases hkn : k ≤ n
    · calc layerCountBound k ≤ lenstraBound n := ih hkn
      _ ≤ layerCountBound (n + 1) * lenstraBound n :=
        Nat.le_mul_of_pos_left _ (layerCountBound_pos_path _)
    · have : k = n + 1 := by omega
      subst this
      exact Nat.le_mul_of_pos_right _ (lenstraBound_pos_path n)


-- created on 2026-10-23
-- updated on 2026-12-30