import Lemma.Tensor.DataSelect.as.FlattenGetSliceSplitAtData.of.GtLength
import Def.Data.Tensor.Prod
open Tensor


@[path, cast]
private lemma simp
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.select d i).data ≃ (X.data.splitAt (d + 1))[i : (s.take (d + 1)).prod:s[d]].flatten := by
-- proof
  apply DataSelect.as.FlattenGetSliceSplitAtData.of.GtLength.simp

@[path]
private lemma ndarray_simp
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  Function.SEq (X.select d i).data
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1))
      ⟨i, (s.take (d + 1)).prod, s[d]⟩)) := by
-- proof
  refine ⟨?_, ?_⟩
  · exact (List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt).symm
  ·
    unfold NDArray.select
    exact cast_heq _ _

/--
attribute generated:
- [path](?lemma=Tensor.DataSelect.as.FlattenGetSliceSplitAtData)
- [cast](?lemma=Tensor.DataSelect.eq.Cast_FlattenGetSliceSplitAtData)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.select d i).data ≃ (X.data.splitAt (d + 1))[i :: s[d]].flatten := by
-- proof
  apply simp

@[path]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  Function.SEq (X.select d i).data
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1))
      ⟨i, (s.take (d + 1)).prod, s[d]⟩)) := by
-- proof
  apply ndarray_simp


-- created on 2026-06-22
-- updated on 2026-12-12
