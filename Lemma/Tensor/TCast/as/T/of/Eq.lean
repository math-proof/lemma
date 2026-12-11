import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Notation.Data.Tensor.Permute


/--
attribute generated:
- [path](?lemma=Tensor.TCast.as.T.of.Eq)
- [cast](?lemma=Tensor.TCast.eq.Cast_T.of.Eq)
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

@[path, cast]
private lemma ndarray
-- given
  (h : s = s')
  (X : NDArray α s) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (cast (congrArg (NDArray α) h) X).T X.T := by
-- proof
  subst h
  rfl


-- created on 2026-07-11
-- updated on 2026-12-11
