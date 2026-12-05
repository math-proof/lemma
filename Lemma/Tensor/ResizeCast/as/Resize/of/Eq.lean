import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Tensor.Tensor


@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s = s')
  (X : Tensor α s)
  (d : Fin s'.length)
  (n : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).resize d n ≃ X.resize ⟨d, by grind⟩ n := by
-- proof
  subst h_s
  simp
  rfl


-- created on 2026-07-10
