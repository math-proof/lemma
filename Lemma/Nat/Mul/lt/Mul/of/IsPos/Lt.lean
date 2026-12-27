module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.Mul.gt.Mul.of.IsPos.Gt
open Chapter2.Nat Nat


/--
[Nat.mul_lt_mul_of_pos_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {a b c: Chapter2.Nat}
-- given
  (h₀ : a < b)
  (h₁ : c.IsPos) :
-- imply
  a * c < b * c := by
-- proof
  rw [← GtIffLt] at h₀ ⊢
  exact Mul.gt.Mul.of.IsPos.Gt h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-27
