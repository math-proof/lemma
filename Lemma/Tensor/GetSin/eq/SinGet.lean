import Lemma.Tensor.GetMap.eq.MapGet
import Theorem.Data.Tensor.Functions
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSin.eq.SinGet)
- [fin](?lemma=Tensor.GetSin.eq.SinGet)
- [comm](?lemma=Tensor.GetSin.eq.SinGet)
- [fin.comm](?lemma=Tensor.GetSin.eq.SinGet)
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
  exact GetMap.eq.MapGet X Sin.sin i


-- created on 2026-09-02
