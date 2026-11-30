import Lemma.Real.SinSub.eq.SubMulSSin_Cos
import Lemma.Vector.GetCos.eq.CosGet
import Lemma.Vector.GetSin.eq.SinGet
import Lemma.Vector.GetSub.eq.SubGetS
open Real Vector


/--
attribute generated:
- [path](?lemma=Vector.SinSub.eq.SubMulSSin_Cos)
- [comm](?lemma=Vector.SinSub.eq.SubMulSSin_Cos)
-/
@[path, comm]
private lemma main
-- given
  (x y : List.Vector ℝ n) :
-- imply
  (x - y).sin = x.sin * y.cos - y.sin * x.cos := by
-- proof
  ext i
  rw [GetSin.eq.SinGet.fin]
  rw [GetSub.eq.SubGetS.fin]
  rw [GetSub.eq.SubGetS.fin]
  rw [GetMul.eq.MulGetS.fin]
  rw [GetMul.eq.MulGetS.fin]
  simp [GetSin.eq.SinGet.fin, GetCos.eq.CosGet.fin]
  simp [Sin.sin, Cos.cos]
  rw [SinSub.eq.SubMulSSin_Cos]

@[path, comm]
private lemma Fun
-- given
  (x y : Fin n → ℝ) :
-- imply
  (x - y).sin = x.sin * y.cos - y.sin * x.cos := by
-- proof
  funext i
  simp [Sin.sin, Cos.cos, Function.sin, Function.cos, Real.SinSub.eq.SubMulSSin_Cos]


-- created on 2026-09-02
-- updated on 2026-11-30
