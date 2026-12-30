module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.InfiniteWord.Tribonacci.Part2
open InfiniteWord
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[tribonacciWordApprox_prefix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma main
  {m n : Nat}
-- given
  (h : m ≤ n) :
-- imply
  List.IsPrefix (tribonacciWordApprox m) (tribonacciWordApprox n) := by
-- proof
  have hadd : ∀ d : Nat,
    List.IsPrefix (tribonacciWordApprox m) (tribonacciWordApprox (m + d)) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨[], List.append_nil _⟩
    | succ d ih =>
      have hidx : m + (d + 1) = (m + d) + 1 := by omega
      rw [hidx]
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs⟩ := tribonacciWordApprox_prefix_succ (m + d)
      exact ⟨t ++ s, by rw [← List.append_assoc, ht, hs]⟩
  have hidx : m + (n - m) = n := by omega
  rw [← hidx]
  exact hadd (n - m)


/--
[tribonacciWordApprox_prefix](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev InfiniteWord.tribonacciWordApprox_prefix := @_root_.main


/--
[tribonacciWordApprox_length_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWordApprox_length_mono_path
  {m n : Nat}
-- given
  (h : m ≤ n) :
-- imply
  (tribonacciWordApprox m).length ≤ (tribonacciWordApprox n).length :=
-- proof
  (main h).length_le


/--
[tribonacciWordApprox_length_mono](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev InfiniteWord.tribonacciWordApprox_length_mono := @_root_.tribonacciWordApprox_length_mono_path


/--
[tribonacciWord_eq_getElem_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWord_eq_getElem_of_le_path
  {k n : Nat}
-- given
  (hkn : k ≤ n)
  (hk : k < (tribonacciWordApprox n).length) :
-- imply
  (tribonacciWordApprox n)[k]'hk = tribonacciWord k := by
-- proof
  unfold tribonacciWord
  exact ((main hkn).getElem (by
    have h := tribonacciWordApprox_length_ge k
    omega)).symm


/--
[tribonacciWord_eq_getElem_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev InfiniteWord.tribonacciWord_eq_getElem_of_le := @_root_.tribonacciWord_eq_getElem_of_le_path


/--
[tribonacciWordApprox_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWordApprox_add_three_eq_path
  {n : Nat} :
-- imply
  tribonacciWordApprox (n + 3) =
    tribonacciWordApprox (n + 2) ++ tribonacciWordApprox (n + 1) ++
    tribonacciWordApprox n := by
-- proof
  apply InfiniteWord.tribonacciWordApprox_add_three n


/--
[tribonacciWordApprox_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev tribonacciWordApprox_add_three_eq := @_root_.tribonacciWordApprox_add_three_eq_path

/--
[tribonacciWordApprox_length_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWordApprox_length_add_three_eq_path
  {n : Nat} :
-- imply
  (tribonacciWordApprox (n + 3)).length =
    (tribonacciWordApprox (n + 2)).length +
    (tribonacciWordApprox (n + 1)).length + (tribonacciWordApprox n).length := by
-- proof
  apply InfiniteWord.tribonacciWordApprox_length_add_three n


/--
[tribonacciWordApprox_length_add_three](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev tribonacciWordApprox_length_add_three_eq := @_root_.tribonacciWordApprox_length_add_three_eq_path

/--
[tribonacciWordApprox_length_ge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWordApprox_length_ge_eq_path
  {n : Nat} :
-- imply
  n + 1 ≤ (tribonacciWordApprox n).length := by
-- proof
  apply InfiniteWord.tribonacciWordApprox_length_ge n


/--
[tribonacciWordApprox_length_ge](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
public abbrev tribonacciWordApprox_length_ge_eq := @_root_.tribonacciWordApprox_length_ge_eq_path

/--
[tribonacciWordApprox_prefix_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/InfiniteWord/Tribonacci.lean)
-/
@[path]
private lemma tribonacciWordApprox_prefix_succ_eq_path
  :
-- imply
  ∀ n : Nat,
    List.IsPrefix (tribonacciWordApprox n) (tribonacciWordApprox (n + 1))
    | 0 => ⟨[.b], rfl⟩
    | 1 => ⟨[.a, .c], rfl⟩
    | n + 2 => by
    have hidx : n + 2 + 1 = n + 3 := by
-- proof
  apply InfiniteWord.tribonacciWordApprox_prefix_succ


-- created on 2026-10-20
-- updated on 2026-12-30