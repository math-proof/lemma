import Def.Data.Tensor.Softmax
import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq


/--
attribute generated:
- [path](?lemma=Tensor.SoftmaxCast.as.Softmax.of.Eq)
- [comm](?lemma=Tensor.Softmax.as.SoftmaxCast.of.Eq)
- [cast](?lemma=Tensor.SoftmaxCast.eq.Cast_Softmax.of.Eq)
-/
@[path, comm, cast]
private lemma main
  [Exp α]
  {s : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).softmax i ≃ X.softmax i := by
-- proof
  aesop

@[path, comm, cast]
private lemma ndarray
  [Exp α]
  {s : List ℕ}
-- given
  (h : s = s')
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    ((cast (congrArg (NDArray α) h) X).softmax i) (X.softmax i) := by
-- proof
  aesop


-- created on 2025-10-31
-- updated on 2026-12-11
