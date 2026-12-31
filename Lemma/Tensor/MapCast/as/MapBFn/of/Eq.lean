import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons


/--
attribute generated:
- [path](?lemma=Tensor.MapCast.as.MapBFn.of.Eq)
- [comm](?lemma=Tensor.MapBFn.as.MapCast.of.Eq)
-/
@[path, comm, cast.comm]
private lemma main
  {f : α → α → α}
-- given
  (h : s = s')
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  (cast (congrArg (Tensor α) h) X).map (f · n.data[0]) ≃ X.map (f · n.data[0]) := by
-- proof
  aesop

@[path, comm, cast.comm]
private lemma ndarray
  {f : α → α → α}
-- given
  (h : s = s')
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  (cast (congrArg (NDArray α) h) X).map (f · (n.data ⟨0, by simp⟩)) ≃ X.map (f · (n.data ⟨0, by simp⟩)) := by
-- proof
  subst h
  rfl


-- created on 2026-08-15
-- updated on 2026-12-10
