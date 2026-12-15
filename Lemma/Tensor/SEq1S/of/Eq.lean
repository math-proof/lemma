import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.HEq.of.SEqDataS.Eq
import Instance.HEqual.NDArray.NDArray
open Tensor


@[path]
private lemma main
  [One α]
-- given
  (h : s = s') :
-- imply
  (1 : Tensor α s) ≃ (1 : Tensor α s') := by
-- proof
  constructor
  ·
    assumption
  ·
    subst h
    apply HEq.of.SEqDataS.Eq rfl
    repeat rw [EqData1'1]
    exact ⟨rfl, heq_of_eq rfl⟩

@[path]
private lemma ndarray
  [One α]
-- given
  (h : s = s') :
-- imply
  (1 : NDArray α s) ＝ (1 : NDArray α s') := by
-- proof
  change SEq _ _
  constructor
  · exact h
  ·
    apply HEq.of.SEqDataS.Eq.ndarray h
    change Function.SEq (1 : Fin s.prod → α) (1 : Fin s'.prod → α)
    constructor
    · rw [h]
    ·
      subst h
      exact heq_of_eq rfl


-- created on 2025-10-31
-- updated on 2026-12-15
