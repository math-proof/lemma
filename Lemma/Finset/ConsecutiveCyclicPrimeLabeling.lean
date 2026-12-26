module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Def.Combinatorics.ConsecutiveCyclicPrimeLabeling.Part2
public import Instance.Decidable.IsConsecutiveCyclicPrimeLabeling
open MetaMathlibExt


/--
[cyclicLabel_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/ConsecutiveCyclicPrimeLabeling.lean)
-/
@[path]
private lemma main
  {n offset : ℕ}
  {i : Fin (2 * n)} :
-- imply
  1 ≤ cyclicLabel n offset i := by
-- proof
  unfold cyclicLabel
  exact Nat.succ_pos _

/--
[cyclicLabel_le_size](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/ConsecutiveCyclicPrimeLabeling.lean)
-/
@[path]
private lemma le_size_aux
  {n offset : ℕ}
  {i : Fin (2 * n)}
-- given
  (hn : n > 0) :
-- imply
  cyclicLabel n offset i ≤ 2 * n := by
-- proof
  unfold cyclicLabel
  apply Nat.succ_le_of_lt
  apply Nat.mod_lt
  exact Nat.mul_pos Nat.zero_lt_two hn

/--
[cyclicLabel_mem_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/ConsecutiveCyclicPrimeLabeling.lean)
-/
@[path]
private lemma mem_range_aux
  {n offset : ℕ}
  {i : Fin (2 * n)}
-- given
  (hn : n > 0) :
-- imply
  1 ≤ cyclicLabel n offset i ∧ cyclicLabel n offset i ≤ 2 * n :=
-- proof
  ⟨main (n := n) (offset := offset) (i := i),
    le_size_aux (n := n) (offset := offset) (i := i) hn⟩

/--
[cyclicLabel_zero_offset_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/ConsecutiveCyclicPrimeLabeling.lean)
-/
@[path]
private lemma zero_offset_zero_aux
  {n : ℕ}
-- given
  (hn : n > 0) :
-- imply
  cyclicLabel n 0 ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ = 1 := by
-- proof
  unfold cyclicLabel
  simp


-- created on 2026-10-20
-- updated on 2026-12-05
