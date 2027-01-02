import Def.Data.Tensor.Unsqueeze
import Def.Tensor.Tensor_Set.Nat.FinLength
import Instance.Data.Tensor.Tensor
import Lemma.Nat.NotLt.is.Ge
import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
import Lemma.List.EqEraseIdx.LeLength
import Def.Tensor_EraseIdx.Tensor
import Lemma.Bool.SEqCast.of.Eq
import Theorem.Data.Tensor.Functions
open List Bool


/--
attribute generated:
- [path](?lemma=Tensor.Keepdim.as.RepeatUnsqueeze)
- [cast](?lemma=Tensor.Keepdim.eq.Cast_RepeatUnsqueeze)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α (s.eraseIdx d)) :
-- imply
  X.keepdim ≃ (X.unsqueeze d).repeat ⟨d, Lt_LengthInsertIdxEraseIdx.GtLength d.isLt 1⟩ s[d] := by
-- proof
  unfold Tensor.keepdim
  simp [d.isLt]
  apply SEqCast.of.Eq
  simp
  apply EqSetInsertIdxEraseIdx.of.GtLength

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α (s.eraseIdx d)) :
-- imply
  X.keepdim ≃ (X.unsqueeze d).repeat ⟨d, Lt_LengthInsertIdxEraseIdx.GtLength d.isLt 1⟩ s[d] := by
-- proof
  unfold NDArray.keepdim
  simp [d.isLt]
  apply SEqCast.of.Eq
  simp
  apply EqSetInsertIdxEraseIdx.of.GtLength


-- created on 2025-10-09
-- updated on 2026-12-09
