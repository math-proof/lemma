import Notation.Logic.SEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {V : N → Sort v}
  {a : V n}
  {b : V n'}
  {g : N → N}
-- given
  (h : a ≃ b)
  (f : {n : N} → V n → V (g n)) :
-- imply
  f a ≃ f b := by
-- proof
  let ⟨h_s, h⟩ := h
  constructor
  repeat congr


-- created on 2025-07-13
-- updated on 2026-12-15
