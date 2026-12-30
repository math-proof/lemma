module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[four_pow_eq_two_pow_two_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
@[path]
private lemma main (n : ℕ) : 4 ^ n = 2 ^ (2 * n) := by
  rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]


/--
[four_pow_eq_two_pow_two_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.four_pow_eq_two_pow_two_mul := @_root_.main



/--
[self_le_four_pow_div_one_twenty_eight_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
@[path]
private lemma self_le_four_pow_div_one_twenty_eight_add_one_path
  {n : ℕ}
-- given
  (hn : 512 ≤ n) :
-- imply
  n ≤ 4 ^ (n / 128 + 1) := by
-- proof
  let m := n / 128
  have hm4 : 4 ≤ m := by
    dsimp [m]
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 128)]
    omega
  have hnlt : n < 128 * (m + 1) := by
    dsimp [m]
    exact Nat.lt_mul_div_succ n (by norm_num : 0 < 128)
  have hmul_general : ∀ m : ℕ, 4 ≤ m → 128 * (m + 1) ≤ 4 ^ (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      calc
        128 * (m + 1 + 1) ≤ 4 * (128 * (m + 1)) := by nlinarith
        _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 1 + 1) := by ring
  exact hnlt.le.trans (hmul_general m hm4)


/--
[self_le_four_pow_div_one_twenty_eight_add_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.self_le_four_pow_div_one_twenty_eight_add_one := @_root_.self_le_four_pow_div_one_twenty_eight_add_one_path



/--
[two_pow_nineteen_mul_div_twelve_le_three_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
@[path]
private lemma two_pow_nineteen_mul_div_twelve_le_three_pow_path
  (n : ℕ) :
-- imply
  2 ^ (19 * (n / 12)) ≤ 3 ^ n := by
-- proof
  let m := n / 12
  have hbase : 2 ^ 19 ≤ 3 ^ 12 := by norm_num
  have hm : 12 * m ≤ n := by
    dsimp [m]
    exact Nat.mul_div_le n 12
  calc
    2 ^ (19 * (n / 12)) = (2 ^ 19) ^ m := by
        dsimp [m]
        rw [pow_mul]
        norm_num
    _ ≤ (3 ^ 12) ^ m := Nat.pow_le_pow_left hbase m
    _ = 3 ^ (12 * m) := by rw [pow_mul]
    _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num : 0 < 3) hm


/--
[two_pow_nineteen_mul_div_twelve_le_three_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.two_pow_nineteen_mul_div_twelve_le_three_pow := @_root_.two_pow_nineteen_mul_div_twelve_le_three_pow_path



/--
[four_pow_mul_two_pow_mul_four_pow_lt_three_pow_mul_four_pow](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/PowerBounds.lean)
-/
@[path]
private lemma four_pow_mul_two_pow_mul_four_pow_lt_three_pow_mul_four_pow_path
  {D E i n : ℕ}
-- given
  (hexp : 2 * D + i + 2 * E < 19 * (i / 12) + 2 * n) :
-- imply
  4 ^ D * (2 ^ i * 4 ^ E) < 3 ^ i * 4 ^ n := by
-- proof
  have hpow : 4 ^ D * (2 ^ i * 4 ^ E) = 2 ^ (2 * D + i + 2 * E) := by
    rw [main D, main E]
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have hlt : 2 ^ (2 * D + i + 2 * E) < 2 ^ (19 * (i / 12) + 2 * n) :=
    Nat.pow_lt_pow_right (by norm_num : 1 < 2) hexp
  have hright : 2 ^ (19 * (i / 12) + 2 * n) ≤ 3 ^ i * 4 ^ n := by
    calc
      2 ^ (19 * (i / 12) + 2 * n) = 2 ^ (19 * (i / 12)) * 2 ^ (2 * n) := by
          rw [pow_add]
      _ ≤ 3 ^ i * 2 ^ (2 * n) :=
        Nat.mul_le_mul_right (2 ^ (2 * n)) (two_pow_nineteen_mul_div_twelve_le_three_pow_path i)
      _ = 3 ^ i * 4 ^ n := by
        rw [main n]
  rw [hpow]
  exact hlt.trans_le hright


-- created on 2026-10-23
-- updated on 2026-12-30