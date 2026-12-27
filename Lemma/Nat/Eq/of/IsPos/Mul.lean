module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.Mul.gt.Mul.of.IsPos.Gt
public import Lemma.Nat.GtIffLt
open Chapter2.Nat Nat
public section


/--
[Nat.mul_cancel_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {a b c: Chapter2.Nat}
-- given
  (h: a * c = b * c)
  (hc: c.IsPos) :
-- imply
  a = b := by
-- proof
    have := lt_trichotomy a b
    obtain hlt | rfl | hgt := this
    ·
      rw [← GtIffLt] at hlt
      replace hlt := Mul.gt.Mul.of.IsPos.Gt hlt hc
      exact False.elim (ne_of_gt hlt h.symm)
    · rfl
    replace hgt := Mul.gt.Mul.of.IsPos.Gt hgt hc
    exact False.elim (ne_of_gt hgt h)


-- created on 2026-10-22
-- updated on 2026-11-30
