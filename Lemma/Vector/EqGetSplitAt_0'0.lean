import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Nat.EqMin.of.Le
import Lemma.Vector.EqGetRange.of.Lt
import Lemma.Vector.GetTake.eq.Get.of.Lt_Min
import Lemma.Vector.GetDrop.eq.Get_Add.of.Lt_Sub
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Bool.EqCast.of.SEq
open Vector Bool Nat


/--
attribute generated:
- [path](?lemma=Vector.EqGetSplitAt_0'0)
- [fin](?lemma=Vector.EqGetSplitAt_0'0)
-/
@[path, fin]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod) :
-- imply
  (v.splitAt 0)[0] = v := by
-- proof
  unfold List.Vector.splitAt
  simp
  unfold List.Vector.unflatten
  simp
  unfold List.Vector.array_slice
  simp
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq
  ·
    intro i
    simp [GetTake.eq.Get.of.Lt_Min]
    rw [GetDrop.eq.Get_Add.of.Lt_Sub]
    simp [GetElem.getElem]
    rw [GetCast.eq.Get.of.Eq.fin (by simp)]
    rfl
  ·
    rw [EqMin.of.Le]
    rw [EqGetRange.of.Lt]
    simp

@[path, Fun]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α) :
-- imply
  (v.splitAt 0)[0] = v := by
-- proof
  funext i
  unfold Function.splitAt
  dsimp
  apply congrArg v
  apply Fin.ext
  simp


-- created on 2025-07-12
-- updated on 2026-12-02
