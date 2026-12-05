import Def.Data.Tensor.Defs.Part4
import Def.Data.Tensor.Repeat
import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq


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
  have h_s := h.left
  subst h_s
  simp [SEq] at *
  grind


-- created on 2025-10-11
