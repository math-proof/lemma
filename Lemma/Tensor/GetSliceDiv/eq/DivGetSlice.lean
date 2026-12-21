import Lemma.Tensor.GetDiv.eq.DivGet
import Lemma.Tensor.GetGetSlice.eq.Get_Add.of.GtSubMin
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetSliceDiv.eq.DivGetSlice)
- [fin](?lemma=Tensor.GetSliceDiv.eq.DivGetSlice.fin)
-/
@[path, fin]
private lemma main
  [Div α]
-- given
  (X : Tensor α (m :: s))
  (a : α)
  (j n : ℕ) :
-- imply
  (X / a)[j:n] = X[j:n] / a := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro t
  have h_t := t.isLt
  simp [Tensor.length, List.LengthSlice.eq.SubMin] at h_t
  apply (GetGetSlice.eq.Get_Add.of.GtSubMin.fin h_t (X / a)).trans
  apply (GetDiv.eq.DivGet.scalar.fin (X := X) (a := a) (i := ⟨j + t, by grind [Tensor.length]⟩)).trans
  apply Eq.symm
  apply (GetDiv.eq.DivGet.scalar.fin (X := X[j:n]) (a := a) (i := t)).trans
  apply congrArg (α := Tensor α s) (fun x => x / a)
  apply GetGetSlice.eq.Get_Add.of.GtSubMin.fin h_t X

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α (m :: s))
  (a : α)
  (j n : ℕ) :
-- imply
  (X / a)[j:n] = X[j:n] / a := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro t
  have h_t := t.isLt
  simp [NDArray.length, List.LengthSlice.eq.SubMin] at h_t
  apply (GetGetSlice.eq.Get_Add.of.GtSubMin.ndarray h_t (X / a)).trans
  apply (GetDiv.eq.DivGet.ndarray_scalar (X := X) (a := a) (i := ⟨j + t, by grind [NDArray.length]⟩)).trans
  apply Eq.symm
  apply (GetDiv.eq.DivGet.ndarray_scalar (X := X[j:n]) (a := a) (i := t)).trans
  apply congrArg (α := NDArray α s) (fun x => x / a)
  apply GetGetSlice.eq.Get_Add.of.GtSubMin.ndarray h_t X


-- created on 2026-08-18
-- updated on 2026-12-21
