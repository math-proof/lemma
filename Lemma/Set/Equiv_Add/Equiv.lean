import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_3.Part4
open Chapter5.Sequence


/--
[Sequence.add_equiv_left](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {a a' b : ℕ → ℚ}
-- given
  (h : Chapter5.Sequence.Equiv a a') :
-- imply
  Equiv (a + b) (a' + b) :=
-- proof
  Chapter5.Sequence.add_equiv_left b h

/--
[Sequence.add_equiv_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma right
  {b b' a : ℕ → ℚ}
-- given
  (h : Equiv b b') :
-- imply
  Equiv (a + b) (a + b') :=
-- proof
  Chapter5.Sequence.add_equiv_right a h


-- created on 2026-10-22
-- updated on 2026-12-17
