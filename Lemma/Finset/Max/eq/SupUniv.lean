import Theorem.Algebra.BigOperators.Reduced.Part2
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Fintype α]
  [Nonempty α]
-- given
  (v : α → ℝ) :
-- imply
  v.max' = Finset.univ.sup' Finset.univ_nonempty v := by
-- proof
  exact rfl


-- created on 2026-10-07
-- updated on 2026-11-30
