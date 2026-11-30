import Instance.Data.Vector.Vector
import Lemma.Vector.Head.eq.Get_0
open Vector


@[path]
private lemma main
  {n : ℕ} :
-- imply
  (List.Vector.range n.succ).head = 0 := by
-- proof
  rw [Head.eq.Get_0.fin]
  simp [List.Vector.get]
  simp [List.Vector.range]

@[path]
private lemma Fun
  {n : ℕ} :
-- imply
  (Function.range n.succ).head = 0 :=
-- proof
  rfl


-- created on 2025-07-11
-- updated on 2026-11-30
