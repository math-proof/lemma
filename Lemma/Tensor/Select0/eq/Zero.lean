import Instance.Data.Tensor.Tensor
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.GetSlice0.eq.Zero
import Lemma.Vector.Flatten0.eq.Zero
open Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
  {o : Fin s.length}
-- given
  (i : Fin s[o]) :
-- imply
  (0 : Tensor α s).select o i = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp only [Tensor.select, EqData0'0, EqSplitAt0_0]
  simp [GetSlice0.eq.Zero, Flatten0.eq.Zero]
  exact EqCast_0'0.of.Eq
    (List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp o.isLt i.isLt)

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
  {o : Fin s.length}
-- given
  (i : Fin s[o]) :
-- imply
  (0 : NDArray α s).select o i = 0 := by
-- proof
  apply ndarray_data_injective
  funext j
  simp only [NDArray.select]
  have h_data : NDArray.data (0 : NDArray α s) = 0 := rfl
  rw [h_data]
  have h_zero :
    Function.flatten
      (Function.getSliceFin
        (Function.splitAt (0 : Fin s.prod → α) (o + 1))
        ⟨i, (s.take (o + 1)).prod, s[o]⟩) = 0 := by
    funext k
    rfl
  rw [h_zero]
  have h_data' : NDArray.data (0 : NDArray α (s.eraseIdx o)) = 0 := rfl
  rw [h_data']
  have h_cast {m n : ℕ} (h : m = n) :
    cast (congrArg (fun k => Fin k → α) h) (0 : Fin m → α) = 0 := by
    subst n
    rfl
  rw [h_cast (List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp o.isLt i.isLt)]


-- created on 2026-09-16
-- updated on 2026-12-14
