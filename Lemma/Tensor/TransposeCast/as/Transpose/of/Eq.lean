import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Def.Data.Tensor.Permute


/--
attribute generated:
- [path](?lemma=Tensor.TransposeCast.as.Transpose.of.Eq)
- [cast](?lemma=Tensor.TransposeCast.eq.Cast_Transpose.of.Eq)
-/
@[path, cast]
private lemma main
-- given
  (h : s = s')
  (X : Tensor α s)
  (i j : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).transpose i j ≃ X.transpose i j := by
-- proof
  subst h
  rfl

@[path, cast]
private lemma ndarray
-- given
  (h : s = s')
  (X : NDArray α s)
  (i j : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (cast (congrArg (NDArray α) h) X |>.transpose i j)
    (X.transpose i j) := by
-- proof
  subst h
  rfl


-- created on 2026-07-11
-- updated on 2026-12-11
