import Lemma.Real.Sin0.eq.Zero
import Lemma.Vector.GetSin.eq.SinGet
open Real Vector


@[path]
private lemma main :
-- imply
  (0 : List.Vector ℝ n).sin = 0 := by
-- proof
  ext i
  rw [GetSin.eq.SinGet.fin, EqGet0_0.fin, Sin0.eq.Zero]

@[path]
private lemma Fun :
-- imply
  (0 : Fin n → ℝ).sin = 0 := by
-- proof
  funext i
  simp [Sin.sin, Function.sin]


-- created on 2026-09-03
-- updated on 2026-11-30
