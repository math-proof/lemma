import Lemma.Bool.Or_AndNot.Or
import Lemma.Bool.IffNotNot
open Bool


@[path]
private lemma main
-- given
  (h : ¬p ∨ q) :
-- imply
  ¬p ∨ (p ∧ q) := by
-- proof
  have := Or_AndNot.Or h
  rwa [IffNotNot] at this


-- created on 2025-04-07
-- updated on 2026-12-15
