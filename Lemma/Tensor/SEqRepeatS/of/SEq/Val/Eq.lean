import Def.Data.Tensor.Repeat
import Notation.Logic.SEq


@[path]
private lemma main
  {X : Tensor α s}
  {X' : Tensor α s'}
  {n n' : ℕ}
  {d : Fin s.length}
  {d' : Fin s'.length}
-- given
  (h_n : n = n')
  (h_d : d.val = d'.val)
  (h : X ≃ X') :
-- imply
  X.repeat d n ≃ X'.repeat d' n' := by
-- proof
  subst h_n
  have := h_d
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind

@[path]
private lemma ndarray
  {X : NDArray α s}
  {X' : NDArray α s'}
  {n n' : ℕ}
  {d : Fin s.length}
  {d' : Fin s'.length}
-- given
  (h_n : n = n')
  (h_d : d.val = d'.val)
  (h : SEq (Vector := fun shape => NDArray α shape) X X') :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (X.repeat d n) (X'.repeat d' n') := by
-- proof
  subst h_n
  have := h_d
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind


-- created on 2025-10-11
-- updated on 2026-12-11
