import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_6_4
open EReal Chapter6 Chapter6.Sequence


/--
[Sequence.lt_limsup_bounds](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_4.lean)
-/
@[path]
private lemma main
  {a:Sequence}
  {x:EReal}
  {N:ℤ}
-- given
  (h: x < a.limsup)
  (h₀: N ≥ a.m) :
-- imply
  ∃ n ≥ N, a n > x :=
-- proof
  Chapter6.Sequence.lt_limsup_bounds h h₀


-- created on 2026-10-22
-- updated on 2026-12-30
