import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part7
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5


/--
[A1_mem_redBlock1_of_red](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {c : Sym2 V → Fin 2}
  {i : Fin 2}
  {h : G.Adj apex (A1 i)}
-- given
  (h₀ : c (s(apex, A1 i)) = 1) :
-- imply
  A1 i ∈ redBlock1 c :=
-- proof
  PikhurkoN5.A1_mem_redBlock1_of_red c i h h₀


-- created on 2026-10-22
-- updated on 2026-12-17
