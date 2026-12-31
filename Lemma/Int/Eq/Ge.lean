import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_6_1.Part3
open Chapter6 Chapter6.Sequence


/--
[Sequence.from_eval](https://github.com/teorth/analysis/blob/main/Analysis/Section_6_1.lean)
-/
@[path]
private lemma main
  {a:Sequence}
  {m₁ n:ℤ}
-- given
  (h₀: n ≥ m₁) :
-- imply
  (a.from m₁) n = a n :=
-- proof
  Chapter6.Sequence.from_eval a h₀


-- created on 2026-10-22
-- updated on 2026-12-31
