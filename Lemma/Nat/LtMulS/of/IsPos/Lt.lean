module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.GtMul.of.IsPos.Gt
public import Lemma.Nat.GtIffLt
open Chapter2.Nat Nat
public section


/--
[Nat.mul_lt_mul_of_pos_left](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {a b c : Chapter2.Nat}
-- given
  (h : a < b)
  (hc : c.IsPos) :
-- imply
  c * a < c * b := by
-- proof
  rw [← GtIffLt] at h ⊢
  apply GtMul.of.IsPos.Gt h hc


-- created on 2026-10-22
-- updated on 2026-11-29
