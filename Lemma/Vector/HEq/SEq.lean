import Notation.Logic.SEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {V : α → Sort v}
  {a : V n}
  {b : V m}
-- given
  (h : a ≃ b) :
-- imply
  a ≍ b := by
-- proof
  simp [SEq] at h
  aesop


-- created on 2025-05-31
-- updated on 2026-12-14
