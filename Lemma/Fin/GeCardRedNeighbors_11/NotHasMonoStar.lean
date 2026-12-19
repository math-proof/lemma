import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part3
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5


/--
[red_from_apex_at_least_11](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {c : Sym2 V → Fin 2}
-- given
  (h₀ : ¬ hasMonoStar G c 0 5) :
-- imply
  (redNeighbors c).card ≥ 11 :=
-- proof
  PikhurkoN5.red_from_apex_at_least_11 c h₀


-- created on 2026-10-22
-- updated on 2026-12-18
