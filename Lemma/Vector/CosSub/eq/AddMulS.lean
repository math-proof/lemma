import Lemma.Real.CosSub.eq.AddMulS
import Lemma.Vector.GetCos.eq.CosGet
import Lemma.Vector.GetSin.eq.SinGet
import Lemma.Vector.GetSub.eq.SubGetS
open Real Vector


/--
attribute generated:
- [path](?lemma=Vector.CosSub.eq.AddMulS)
- [comm](?lemma=Vector.CosSub.eq.AddMulS)
-/
@[path, comm]
private lemma main
-- given
  (x y : List.Vector ℝ n) :
-- imply
  (x - y).cos = x.cos * y.cos + x.sin * y.sin := by
-- proof
  ext i
  rw [GetCos.eq.CosGet.fin]
  rw [GetSub.eq.SubGetS.fin]
  rw [GetAdd.eq.AddGetS.fin]
  rw [GetMul.eq.MulGetS.fin]
  rw [GetMul.eq.MulGetS.fin]
  simp [GetCos.eq.CosGet.fin, GetSin.eq.SinGet.fin]
  simp [Cos.cos, Sin.sin]
  rw [CosSub.eq.AddMulS]

@[path, comm]
private lemma Fun
-- given
  (x y : Fin n → ℝ) :
-- imply
  (x - y).cos = x.cos * y.cos + x.sin * y.sin := by
-- proof
  ext i
  simp only [Function.cos]
  exact Real.CosSub.eq.AddMulS x[i] y[i]


-- created on 2026-09-02
-- updated on 2026-11-29
