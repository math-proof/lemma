import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4
import Def.Data.Tensor.Repeat


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s = s')
  (h_d : s.length > d)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  X.repeat ⟨d, h_d⟩ n ≃ (cast (congrArg (Tensor α) h) X).repeat ⟨d, by simpa [← h]⟩ n := by
-- proof
  subst h
  rfl


-- created on 2025-10-10
