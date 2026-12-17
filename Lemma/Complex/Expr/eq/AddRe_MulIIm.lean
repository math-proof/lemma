import Lemma.Complex.Eq.Eq_Im.Eq_Re
open Complex


@[path]
private lemma main
  {z : ℂ} :
-- imply
  z = re z + I * im z := by
-- proof
  apply Eq.Eq_Im.Eq_Re <;> simp


-- created on 2018-03-11
-- updated on 2026-12-17
