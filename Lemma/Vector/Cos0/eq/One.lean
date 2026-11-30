import Lemma.Real.Cos0.eq.One
import Lemma.Vector.GetCos.eq.CosGet
open Real Vector


@[path]
private lemma main :
-- imply
  (0 : List.Vector ℝ n).cos = 1 := by
-- proof
  ext i
  rw [GetCos.eq.CosGet.fin, EqGet0_0.fin, Cos0.eq.One, List.EqGet__1.fin]

@[path]
private lemma Fun :
-- imply
  (0 : Fin n → ℝ).cos = 1 := by
-- proof
  ext i
  simp [Function.cos, Real.Cos0.eq.One]


-- created on 2026-09-03
-- updated on 2026-11-29
