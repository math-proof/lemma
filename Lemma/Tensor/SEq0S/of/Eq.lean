import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.HEq.of.SEqDataS.Eq
import Instance.HEqual.NDArray.NDArray
open Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (h : s = s') :
-- imply
  (0 : Tensor α s) ≃ (0 : Tensor α s') := by
-- proof
  constructor
  ·
    assumption
  ·
    subst h
    apply HEq.of.SEqDataS.Eq rfl
    repeat rw [EqData0'0]
    exact ⟨rfl, heq_of_eq rfl⟩

@[path]
private lemma ndarray
  [Zero α]
-- given
  (h : s = s') :
-- imply
  (0 : NDArray α s) ＝ (0 : NDArray α s') := by
-- proof
  change SEq _ _
  constructor
  · exact h
  ·
    apply HEq.of.SEqDataS.Eq.ndarray h
    change Function.SEq (0 : Fin s.prod → α) (0 : Fin s'.prod → α)
    constructor
    · rw [h]
    ·
      subst h
      exact heq_of_eq rfl


-- created on 2025-10-31
-- updated on 2026-12-15
