import Lemma.Real.CosNeg.eq.Cos
import Lemma.Vector.GetCos.eq.CosGet
open Real Vector


@[path]
private lemma main
-- given
  (x : List.Vector ℝ n) :
-- imply
  (-x).cos = x.cos := by
-- proof
  ext i
  rw [GetCos.eq.CosGet.fin, GetNeg.eq.NegGet.fin, CosNeg.eq.Cos, GetCos.eq.CosGet.fin]

@[path]
private lemma Fun
-- given
  (x : Fin n → ℝ) :
-- imply
  (-x).cos = x.cos := by
-- proof
  ext i
  simp [Function.cos, Real.CosNeg.eq.Cos]


-- created on 2026-09-03
-- updated on 2026-11-29
