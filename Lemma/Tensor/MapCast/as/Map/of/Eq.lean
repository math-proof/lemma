import Theorem.Logic.SEq
import Def.Data.Tensor.Defs.Part4


/--
attribute generated:
- [path](?lemma=Tensor.MapCast.as.Map.of.Eq)
- [comm 1](?lemma=Tensor.MapCast.as.Map.of.Eq)
- [cast](?lemma=Tensor.MapCast.as.Map.of.Eq)
- [cast.comm](?lemma=Tensor.MapCast.as.Map.of.Eq)
-/
@[path, comm 1, cast, cast.comm]
private lemma main
-- given
  (h_s : s = s')
  (X : Tensor α s)
  (f : α → β) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).map f ≃ X.map f := by
-- proof
  aesop


-- created on 2026-08-07
