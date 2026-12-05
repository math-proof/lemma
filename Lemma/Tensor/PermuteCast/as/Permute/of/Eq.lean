import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4
import Notation.Data.Tensor.Permute


@[path, cast]
private lemma main
  {s : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s)
  (i : Fin s.length)
  (d : ℤ):
-- imply
  (cast (congrArg (Tensor α) h) X).permute ⟨i, by grind⟩ d ≃ X.permute i d := by
-- proof
  aesop


-- created on 2025-12-01
