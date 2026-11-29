import Theorem.Logic.SEq
import Def.Data.Tensor.Defs.Part4
import Notation.Data.Tensor.Permute


/--
attribute generated:
- [path](?lemma=Tensor.TCast.as.T.of.Eq)
- [cast](?lemma=Tensor.TCast.as.T.of.Eq)
-/
@[path, cast]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h) X)ᵀ ≃ Xᵀ := by
-- proof
  subst h
  rfl


-- created on 2026-07-11
-- updated on 2026-10-26
