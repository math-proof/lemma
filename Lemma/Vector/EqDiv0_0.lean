import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.EqGet0_0
open Vector


@[path]
private lemma main
  [GroupWithZero α]
-- given
  (x : List.Vector α n) :
-- imply
  0 / x = 0 := by
-- proof
  apply Eq.of.All_EqGetS
  intro i
  rw [EqGet0_0]
  simp [HDiv.hDiv]
  simp [Div.div]
  simp [GetElem.getElem]
  left
  rw [EqGet0_0.fin]

@[path]
private lemma Fun
  [GroupWithZero α]
-- given
  (x : Fin n → α) :
-- imply
  0 / x = 0 := by
-- proof
  ext i
  exact zero_div x[i]


-- created on 2025-09-04
-- updated on 2026-11-29
