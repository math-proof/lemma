import Lemma.Tensor.GetMap.eq.MapGet
import Def.Tensor.Tensor.Function
import Class.Analysis.SpecialFunctions.Trigonometric
import Def.Tensor.Tensor
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSin.eq.SinGet)
- [fin](?lemma=Tensor.GetSin.eq.SinGet.fin)
- [comm](?lemma=Tensor.SinGet.eq.GetSin)
- [fin.comm](?lemma=Tensor.SinGet.eq.GetSin.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Sin α]
-- given
  (X : Tensor α s)
  (i : Fin X.length) :
-- imply
  X.sin[i]'(by simp [Tensor.sin, LengthMap.eq.Length]) = X[i].sin := by
-- proof
  simp [Tensor.sin]
  exact GetMap.eq.MapGet Sin.sin i

@[path, comm]
private lemma ndarray
  [Sin α]
-- given
  (X : NDArray α s)
  (i : Fin X.length) :
-- imply
  X.sin[i]'(by simpa only [NDArray.sin, LengthMap.eq.Length.ndarray] using i.isLt) = X[i].sin := by
-- proof
  simp [NDArray.sin]
  exact GetMap.eq.MapGet.ndarray Sin.sin i


-- created on 2026-09-02
-- updated on 2026-12-17
