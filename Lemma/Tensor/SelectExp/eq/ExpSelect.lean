import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.List.MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData
import Lemma.Vector.ExpCast.as.Exp.of.Eq
import Lemma.Vector.ExpFlatten.eq.FlattenExp
import Lemma.Vector.ExpGetSlice.eq.GetSliceExp
import Lemma.Vector.ExpSplitAt.eq.SplitAtExp
open Bool Exp List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SelectExp.eq.ExpSelect)
- [comm](?lemma=Tensor.ExpSelect.eq.SelectExp)
-/
@[path, comm]
private lemma main
  [Exp α]
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (exp X).select d i = exp (X.select d i) := by
-- proof
  apply Eq.of.EqDataS
  conv_rhs => rw [DataExp.eq.ExpData]
  rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  conv_rhs => rw [DataSelect.eq.Cast_FlattenGetSliceSplitAtData.simp]
  have h_length_slice := MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength d.isLt i.isLt
  rw [ExpCast.eq.Cast_Exp.of.Eq]
  ·
    apply Cast.of.SEq.Eq
    ·
      simp [h_length_slice]
    ·
      apply SEq.of.Eq
      rw [ExpFlatten.eq.FlattenExp]
      congr
      rw [ExpGetSlice.eq.GetSliceExp]
      congr
      rw [ExpSplitAt.eq.SplitAtExp]
      congr
  ·
    simp [h_length_slice]

@[path, comm]
private lemma ndarray
  [Exp α]
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  (exp X).select d i = exp (X.select d i) := by
-- proof
  have h_length_slice := MulLength_MulProdTake.eq.ProdEraseIdx.Lt_Get.GtLength (s := s) (i := i) (d := d) (by simp) (by simp)
  apply congrArg NDArray.mk
  funext j
  simp only [NDArray.select]
  have hcast {m n : ℕ} (h : m = n) (v : Fin m → α) (j : Fin n) :
    Exp.exp (cast (congrArg (fun k => Fin k → α) h) v) j =
      cast (congrArg (fun k => Fin k → α) h) (Exp.exp v) j := by
    cases h
    rfl
  rw [hcast _ _ j]
  congr 1
  simpa [h_length_slice] using h_length_slice


-- created on 2025-11-17
-- updated on 2026-12-15
