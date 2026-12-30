import Lemma.List.EqDrop.LeLength
import Lemma.List.DropDrop.eq.Drop_Add
import Lemma.List.DropPermute.eq.AppendRotateTakeDrop
import Lemma.Nat.EqMin.of.Le
import Theorem.Data.List.List.Part2
open Nat List


@[path]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length)
  (d : ℕ) :
-- imply
  (s.permute i d).drop (i + d + 1) = s.drop (i + d + 1) := by
-- proof
  if h : s.length > i + d then
    conv_lhs => rw [AddAdd.eq.Add_Add]
    rw [Drop_Add.eq.DropDrop]
    rw [DropPermute.eq.AppendRotateTakeDrop]
    rw [EqDropAppend.EqLength]
    rw [List.length_rotate]
    rw [LengthTake.eq.Min_Length]
    rw [LengthDrop.eq.SubLength]
    rw [EqMin.of.Le]
    omega
  else
    repeat rw [EqDrop.LeLength]
    ·
      omega
    ·
      rw [List.length_permute]
      omega


-- created on 2025-10-14
-- updated on 2025-10-27
