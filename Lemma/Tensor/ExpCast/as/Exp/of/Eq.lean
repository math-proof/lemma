import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.Data.Tensor.Exp
open Bool Fin


/--
attribute generated:
- [path](?lemma=Tensor.ExpCast.as.Exp.of.Eq)
- [cast](?lemma=Tensor.ExpCast.eq.Cast_Exp.of.Eq)
-/
@[path, cast]
private lemma main
  [Exp α]
-- given
  (h : s = s')
  (X : Tensor α s) :
-- imply
  Exp.exp (cast (congrArg (Tensor α) h) X) ≃ Exp.exp X := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    grind
  .
    assumption

@[path, cast]
private lemma ndarray
  [Exp α]
-- given
  (h : s = s')
  (X : NDArray α s) :
-- imply
  Exp.exp (cast (congrArg (NDArray α) h) X) ≃ Exp.exp X := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    grind
  .
    assumption


-- created on 2025-11-29
-- updated on 2026-12-14
