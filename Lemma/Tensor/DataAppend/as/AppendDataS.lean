import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
open Bool Fin


/--
attribute generated:
- [path](?lemma=Tensor.DataAppend.as.AppendDataS)
- [comm](?lemma=Tensor.AppendDataS.as.DataAppend)
- [cast](?lemma=Tensor.DataAppend.eq.Cast_AppendDataS)
-/
@[path, comm, cast]
private lemma main
-- given
  (A : Tensor α (m :: s))
  (B : Tensor α (n :: s)) :
-- imply
  (Tensor.vstack A B).data ≃ A.data ++ B.data := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    simp [Tensor.vstack]
  .
    grind

@[path, comm, cast]
private lemma ndarray
-- given
  (A : NDArray α (m :: s))
  (B : NDArray α (n :: s)) :
-- imply
  SEq (Vector := fun k => Fin k → α) (NDArray.vstack A B).data (A.data ++ B.data) := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  ·
    simp [NDArray.vstack]
    rfl
  ·
    grind


-- created on 2026-01-10
-- updated on 2026-12-28
