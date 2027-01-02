import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_EraseIdx.FinGet.FinLength
open Bool List


@[path]
private lemma simp
  {s : List ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.select ⟨d, h⟩ i).data ≃ (X.data.splitAt (d + 1))[i : (s.take (d + 1)).prod : s[d]].flatten := by
-- proof
  unfold Tensor.select
  simp
  apply SEqCast.of.SEq.Eq (List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h i.isLt)
  rfl

@[path]
private lemma ndarray_simp
  {s : List ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  Function.SEq (X.select ⟨d, h⟩ i).data
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1))
      ⟨i, (s.take (d + 1)).prod, s[d]⟩)) := by
-- proof
  refine ⟨?_, ?_⟩
  · exact (List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp h i.isLt).symm
  ·
    unfold NDArray.select
    exact cast_heq _ _

@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > d)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  (X.select ⟨d, h⟩ i).data ≃ (X.data.splitAt (d + 1))[i :: s[d]].flatten := by
-- proof
  apply simp

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > d)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  Function.SEq (X.select ⟨d, h⟩ i).data
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1))
      ⟨i, (s.take (d + 1)).prod, s[d]⟩)) := by
-- proof
  apply ndarray_simp


-- created on 2025-11-10
-- updated on 2026-12-28
