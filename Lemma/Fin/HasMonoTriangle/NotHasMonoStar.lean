import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part7
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5


/--
[red_triangle_of_no_blue_star](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {c : Sym2 V → Fin 2}
-- given
  (h : ¬ hasMonoStar G c 0 5) :
-- imply
  hasMonoTriangle G c 1 :=
-- proof
  PikhurkoN5.red_triangle_of_no_blue_star c h


-- created on 2026-10-22
-- updated on 2026-12-20
