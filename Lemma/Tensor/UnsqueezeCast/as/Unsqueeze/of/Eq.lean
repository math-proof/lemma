import Theorem.SEq.SEq.Type
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.SEq
import Def.Data.Tensor.Unsqueeze


/--
attribute generated:
- [path](?lemma=Tensor.UnsqueezeCast.as.Unsqueeze.of.Eq)
- [comm](?lemma=Tensor.Unsqueeze.as.UnsqueezeCast.of.Eq)
- [cast](?lemma=Tensor.UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq)
-/
@[path, comm, cast]
private lemma main
  {s : List ℕ}
-- given
  (h : s = s')
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  (cast (congrArg (Tensor α) h) X).unsqueeze d ≃ X.unsqueeze d := by
-- proof
  subst h
  rfl

@[path, comm, cast]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s = s')
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    ((cast (congrArg (NDArray α) h) X).unsqueeze d)
    (X.unsqueeze d) := by
-- proof
  subst h
  rfl


-- created on 2025-10-10
-- updated on 2026-12-11
