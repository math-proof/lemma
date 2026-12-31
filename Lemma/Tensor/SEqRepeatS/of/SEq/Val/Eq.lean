import Def.Tensor.Tensor_Set.Nat.FinLength
import Notation.Logic.SEq
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual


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
  (h : X ＝ X') :
-- imply
  (X.repeat d n) ＝ (X'.repeat d' n') := by
-- proof
  change SEq _ _ at h ⊢
  subst h_n
  have := h_d
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind


-- created on 2025-10-11
-- updated on 2026-12-11
