import Lemma.List.GetSet.eq.Get.of.Ne.GtLength
import Instance.Data.Tensor.Tensor
open List Tensor


@[path]
private lemma main
  [Zero α]
  {i : Fin s.length}
-- given
  (h_i : i.val > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (X.resize i n).length = X.length := by
-- proof
  repeat rw [Length.eq.Get_0.of.GtLength_0]
  ·
    have h_ne : i.val ≠ 0 := Nat.ne_of_gt h_i
    rw [GetSet.eq.Get.of.Ne.GtLength (by grind) h_ne]
  ·
    grind

@[path]
private lemma ndarray
  [Zero α]
  {i : Fin s.length}
-- given
  (h_i : i.val > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (X.resize i n).length = X.length := by
-- proof
  cases s with
  | nil => exact i.elim0
  | cons a rest =>
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => simp at h_i
    | succ k => rfl


-- created on 2026-07-13
-- updated on 2026-12-10
