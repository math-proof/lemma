import Lemma.List.GetSet.eq.Get.of.Ne.GtLength
import Instance.Data.Tensor.Tensor
open List Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  (X.resize i (s[0]'(by linarith [i.isLt]))).length = X.length := by
-- proof
  have h_i := i.isLt
  repeat rw [Length.eq.Get_0.of.GtLength_0]
  ·
    if h_i : i = ⟨0, by grind⟩ then
      simp [h_i]
    else
      rw [GetSet.eq.Get.of.Ne.GtLength (by grind)]
      grind
  ·
    grind

@[path]
private lemma ndarray
  [Zero α]
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  (X.resize i (s[0]'(by linarith [i.isLt]))).length = X.length := by
-- proof
  cases s with
  | nil => exact i.elim0
  | cons a rest =>
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => rfl
    | succ k => rfl


-- created on 2026-07-09
-- updated on 2026-12-10
