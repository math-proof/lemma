module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Data.Nat.Digits.Reverse
open Nat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[reverseDigits_base_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Nat/Digits/Reverse.lean)
-/
@[path]
private lemma main
  {n : ℕ} :
-- imply
  reverseDigits 0 n = n := by
-- proof
  apply Nat.reverseDigits_base_zero n


/--
[reverseDigits_base_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Nat/Digits/Reverse.lean)
-/
public abbrev reverseDigits_base_zero_eq := @_root_.main

/--
[reverseDigits_base_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Data/Nat/Digits/Reverse.lean)
-/
@[path]
private lemma reverseDigits_base_one_eq_path
  {n : ℕ} :
-- imply
  reverseDigits 1 n = n := by
-- proof
  apply Nat.reverseDigits_base_one n


-- created on 2026-10-20
-- updated on 2026-12-30