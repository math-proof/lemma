import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part7
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5


/--
[exists_red_clique_neighbor](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {c : Sym2 V → Fin 2}
-- given
  (h₀ : ¬ hasMonoStar G c 0 5) :
-- imply
  (∃ i : Fin 2, G.Adj apex (A1 i) ∧ c (s(apex, A1 i)) = 1) ∨
      (∃ i : Fin 3, G.Adj apex (A2 i) ∧ c (s(apex, A2 i)) = 1) :=
-- proof
  PikhurkoN5.exists_red_clique_neighbor c h₀


-- created on 2026-10-22
-- updated on 2026-12-17
