import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.erdos_613.Part7
open Classical
open scoped BigOperators
open PikhurkoN5.V PikhurkoN5


/--
[triangle_or_blueStar_from_block1](https://github.com/teorth/analysis/blob/main/Analysis/Misc/erdos_613.lean)
-/
@[path]
private lemma main
  {c : Sym2 V → Fin 2}
  {i : Fin 2}
-- given
  (h₀ : (redBlock1 c).card ≥ 6)
  (h₁ : G.Adj apex (A1 i))
  (h₂ : c (s(apex, A1 i)) = 1) :
-- imply
  hasMonoTriangle G c 1 ∨ hasMonoStar G c 0 5 :=
-- proof
  PikhurkoN5.triangle_or_blueStar_from_block1 c h₀ i h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-20
