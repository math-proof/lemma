import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
import Lemma.Nat.EqMod_1'0
import Lemma.Tensor.SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet
import Lemma.Tensor.SEqSelectUnsqueeze.of.GeLength
open Tensor List Bool Nat


/--
attribute generated:
- [path](?lemma=Tensor.Sum.eq.SelectKeepdimSum)
- [comm](?lemma=Tensor.SelectKeepdimSum.eq.Sum)
-/
@[path, comm]
private lemma main
  [Add α] [Zero α]
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  X.sum d = (X.sum d).keepdim.select d i := by
-- proof
  unfold Tensor.keepdim
  simp
  have h_d := d.isLt
  have h_dim := Lt_LengthInsertIdxEraseIdx.GtLength h_d 1
  have h_set : (((s.eraseIdx d).insertIdx d 1).set d (s[d] * ((s.eraseIdx d).insertIdx d 1)[d])) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have h_cast := SelectCast.eq.Cast_Select.of.Eq
    (i := ⟨i, by simp⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set
    (X := (((X.sum d).unsqueeze d).repeat ⟨d, h_dim⟩ s[d]))
  simp at h_cast
  simp [h_cast]
  apply Eq_Cast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    apply SEq.symm ∘ (SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet (by simp) ((X.sum d).unsqueeze d) (i := i) (d := ⟨d, by simpa⟩) (n := s[d])).trans
    simp [EqMod_1'0] at *
    apply SEqSelectUnsqueeze.of.GeLength
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_d]
    omega

@[path, comm]
private lemma ndarray
  [Add α] [Zero α]
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  X.sum d = (X.sum d).keepdim.select d i := by
-- proof
  unfold NDArray.keepdim
  simp
  have h_d := d.isLt
  have h_dim := Lt_LengthInsertIdxEraseIdx.GtLength h_d 1
  have h_set : (((s.eraseIdx d).insertIdx d 1).set d (s[d] * ((s.eraseIdx d).insertIdx d 1)[d])) = s := by
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  have h_cast := SelectCast.eq.Cast_Select.of.Eq.ndarray
    (i := ⟨i, by simp⟩) (d := ⟨d, by rw [LengthSet.eq.Length]; omega⟩) h_set
    (X := (((X.sum d).unsqueeze d).repeat ⟨d, h_dim⟩ s[d]))
  simp at h_cast
  simp [h_cast]
  apply Eq_Cast.of.SEq.Eq
  ·
    simp [EqSetInsertIdxEraseIdx.of.GtLength]
  ·
    apply SEq.symm ∘ (SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet.ndarray (by simp) ((X.sum d).unsqueeze d) (i := i) (d := ⟨d, by simpa⟩) (n := s[d])).trans
    simp [EqMod_1'0] at *
    apply SEqSelectUnsqueeze.of.GeLength.ndarray
    rw [LengthEraseIdx.eq.SubLength_1.of.GtLength h_d]
    omega


-- created on 2025-10-05
-- updated on 2026-12-25
