import Lemma.Real.SinNeg.eq.NegSin
import Lemma.Vector.GetSin.eq.SinGet
open Real Vector


@[path]
private lemma main
-- given
  (x : List.Vector ℝ n) :
-- imply
  (-x).sin = -x.sin := by
-- proof
  ext i
  rw [GetSin.eq.SinGet.fin, GetNeg.eq.NegGet.fin, SinNeg.eq.NegSin, GetNeg.eq.NegGet.fin, GetSin.eq.SinGet.fin]

@[path]
private lemma Fun
-- given
  (x : Fin n → ℝ) :
-- imply
  (-x).sin = -x.sin := by
-- proof
  funext i
  simp [Sin.sin, Function.sin]


-- created on 2026-09-03
-- updated on 2026-11-30
