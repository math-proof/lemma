module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Part1Ch7PowerDifference
open Ramanujan.Part1Ch7
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Part1Ch7PowerDifference](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7PowerDifference.lean)
-/
@[path]
private lemma main :
-- imply
  chapter7Admissible 0 :=
-- proof
  chapter7Admissible_zero


/--
[Part1Ch7PowerDifference](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7PowerDifference.lean)
-/
public abbrev chapter7Admissible_zero_eq := @_root_.main


/--
[Part1Ch7PowerDifference](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7PowerDifference.lean)
-/
@[path]
private lemma chapter7PowerDifferenceTerm_zero_left_eq_path
-- given
  (x : ℂ)
  (j : ℕ) :
-- imply
  chapter7PowerDifferenceTerm 0 x j = 0 :=
-- proof
  chapter7PowerDifferenceTerm_zero_left x j


/--
[Part1Ch7PowerDifference](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7PowerDifference.lean)
-/
public abbrev chapter7PowerDifferenceTerm_zero_left_eq := @_root_.chapter7PowerDifferenceTerm_zero_left_eq_path


/--
[Part1Ch7PowerDifference](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/Ramanujan/Part1Ch7PowerDifference.lean)
-/
@[path]
private lemma chapter7PowerDifferenceTerm_zero_right_eq_path
-- given
  (r : ℂ)
  (j : ℕ) :
-- imply
  chapter7PowerDifferenceTerm r 0 j = 0 :=
-- proof
  chapter7PowerDifferenceTerm_zero_right r j


-- created on 2026-10-10
-- updated on 2026-12-30