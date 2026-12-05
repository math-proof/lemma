import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4
import Def.Data.Tensor.Repeat


@[path, cast]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  (cast (congrArg (Tensor α) h) X).repeat ⟨d, by simp [← h]⟩ n ≃ X.repeat d n := by
-- proof
  subst h
  rfl


-- created on 2025-10-10
