import Lemma.Bool.And_Or.is.OrAndS
open Bool


@[path]
private lemma main
-- given
  (h : t ∨ p ∧ (q ∨ r)) :
-- imply
  t ∨ p ∧ q ∨ p ∧ r := by
-- proof
  simpa [OrAndS.is.And_Or] using h


-- created on 2018-02-22
-- updated on 2026-12-15
