import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Misc.FiniteChoice


/--
[finite_choice](https://github.com/teorth/analysis/blob/main/Analysis/Misc/FiniteChoice.lean)
-/
@[path]
private lemma main
  {X : Type u}
  {f : X → ℕ}
  {N : ℕ}
-- given
  (h : ∀ n < N, ∃ x, f x = n) :
-- imply
  ∃ g : Fin N → X, ∀ n, f (g n) = n :=
-- proof
  finite_choice h


-- created on 2026-10-22
-- updated on 2026-12-17
