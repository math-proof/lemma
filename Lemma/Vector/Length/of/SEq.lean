import Theorem.Logic.SEq
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a ≃ b) :
-- imply
  a.length = b.length := by
-- proof
  simp [h.left]

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : Function.SEq a b) :
-- imply
  a.length = b.length := by
-- proof
  simp [Function.length, h.left]


-- created on 2025-05-31
-- updated on 2026-12-02
