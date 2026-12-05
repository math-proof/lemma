import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4
import Def.Data.Tensor.Sum
@[path, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (h : s = s')
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).sum i ≃ X.sum i := by
-- proof
  subst h
  rfl


-- created on 2025-10-31
