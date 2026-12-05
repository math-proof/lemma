import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Tensor.Defs.Part4


/--
attribute generated:
- [path](?lemma=Tensor.MapCast.as.MapBFn.of.Eq)
- [comm](?lemma=Tensor.MapCast.as.MapBFn.of.Eq)
- [cast.comm](?lemma=Tensor.MapCast.as.MapBFn.of.Eq)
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


-- created on 2026-08-15
