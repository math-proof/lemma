import Lemma.Tensor.GtLength
import Lemma.Tensor.EqGet0_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.EqGet0_0.of.Eq_0)
- [fin](?lemma=Tensor.EqGet0_0.of.Eq_0.fin)
-/
@[path, fin]
private lemma main
  [Zero α]
  {X : Tensor α s}
-- given
  (h : X = 0)
  (i : Fin X.length) :
-- imply
  X[i] = 0 :=
-- proof
  h.symm.subst (motive := fun X : Tensor α s => X[i]'(by apply GtLength) = 0) (EqGet0_0 ⟨i, by grind⟩)

@[path]
private lemma ndarray
  [Zero α]
  {X : NDArray α s}
-- given
  (h : X = 0)
  (i : Fin X.length) :
-- imply
  X[i] = 0 :=
-- proof
  h.symm.subst (motive := fun Y : NDArray α s => Y[i]'(by apply GtLength.ndarray i Y) = 0)
    (EqGet0_0.ndarray ⟨i, by grind⟩)


-- created on 2025-12-06
-- updated on 2026-12-15
