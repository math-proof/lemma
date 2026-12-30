module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.SylvesterSchur.ErdosPowerBounds
public import Lemma.Nat.SylvesterSchur.ResidualLarge.ScaledTernaryBound
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[central_layers_le_four_pow_of_lt_three_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/CentralOffsetBound.lean)
-/
@[path]
private lemma main {n N : ℕ}
  (hn : 945 ≤ n) (_hNlo : 2 * n ≤ N) (hNlt : N < 3 * n) :
  (∏ j ∈ Finset.range (Nat.log 2 N),
    if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) ≤
    4 ^ (N / 3 + n / 15 + n / 5) := by
  have hsqrt : Nat.sqrt N ≤ n / 15 :=
    sqrt_le_div_fifteen_of_le_four_mul (by omega : 900 ≤ n) (by omega : N ≤ 4 * n)
  have hroot_log : Nat.nthRoot 3 N * Nat.log 2 N ≤ n / 5 :=
    nthRoot_three_mul_log_le_one_fifth_of_le_four_mul hn (by omega : N ≤ 4 * n)
  have hlayers := erdos_layers_le_four_pow_three_layers N (N / 3)
  calc
    (∏ j ∈ Finset.range (Nat.log 2 N),
        if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N))
        ≤ 4 ^ (N / 3 + Nat.sqrt N + Nat.nthRoot 3 N * Nat.log 2 N) := hlayers
    _ ≤ 4 ^ (N / 3 + n / 15 + n / 5) := by
      apply Nat.pow_le_pow_right (by norm_num : 0 < 4)
      omega


/--
[central_layers_le_four_pow_of_lt_three_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/CentralOffsetBound.lean)
-/
public abbrev Nat.SylvesterSchur.Internal.central_layers_le_four_pow_of_lt_three_mul := @_root_.main


/--
[second_residual_large_central_offset_bound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/SylvesterSchur/ResidualLarge/CentralOffsetBound.lean)
-/
@[path]
private lemma second_residual_large_central_offset_bound_path
  {n k : ℕ}
-- given
  (hn : 945 ≤ n)
  (hk : n < k)
  (hcentral : k + n - 1 < 3 * n) :
-- imply
  n * (2 ^ (k - n - 1) * (∏ j ∈ Finset.range (Nat.log 2 (k + n - 1)), if j = 0 then primorial ((k + n - 1) / 3) else primorial (Nat.nthRoot (j + 1) (k + n - 1)))) < 3 ^ (k - n - 1) * 4 ^ n := by
-- proof
  let N := k + n - 1
  let i := k - n - 1
  let D := n / 128 + 1
  let E := N / 3 + n / 15 + n / 5
  have hNlo : 2 * n ≤ N := by
    dsimp [N]
    omega
  have hprod :
      (∏ j ∈ Finset.range (Nat.log 2 N),
          if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N)) ≤
        4 ^ E := by
    dsimp [E]
    exact main hn hNlo (by simpa [N] using hcentral)
  have hnfac : n ≤ 4 ^ D := by
    dsimp [D]
    exact self_le_four_pow_div_one_twenty_eight_add_one (by omega : 512 ≤ n)
  have hleft :
      n * (2 ^ i *
        (∏ j ∈ Finset.range (Nat.log 2 N),
          if j = 0 then primorial (N / 3) else primorial (Nat.nthRoot (j + 1) N))) ≤
        4 ^ D * (2 ^ i * 4 ^ E) :=
    Nat.mul_le_mul hnfac (Nat.mul_le_mul_left (2 ^ i) hprod)
  have hexp : 2 * D + i + 2 * E < 19 * (i / 12) + 2 * n := by
    dsimp [D, E, i, N]
    omega
  have hright : 4 ^ D * (2 ^ i * 4 ^ E) < 3 ^ i * 4 ^ n :=
    four_pow_mul_two_pow_mul_four_pow_lt_three_pow_mul_four_pow hexp
  simpa [N, i] using hleft.trans_lt hright


-- created on 2026-10-23
-- updated on 2026-12-30