import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_707.Part4
open Mainstep


/--
[first_fixed](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_707.lean)
-/
@[path]
private lemma main
  [Hypotheses]
  {x:B}
-- given
  (h₀: x.val ≠ 2) :
-- imply
  f (two_mul_sub_one_notin h₀) x = x :=
-- proof
  Mainstep.first_fixed h₀


-- created on 2026-10-22
-- updated on 2027-01-01
