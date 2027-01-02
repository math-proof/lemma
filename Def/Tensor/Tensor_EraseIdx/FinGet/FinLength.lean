module
public import Structure.Data.Tensor.Defs
public import Lemma.List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength
public import Def.ListNat.SimeqSize_FinProd
@[expose] public section
open List Tensor


/--
[select](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.select.html)
-/
def Tensor.select (X : Tensor α s) (d : Fin s.length) (i : Fin s[d]) : Tensor α (s.eraseIdx d) :=
  ⟨cast (congrArg (List.Vector α) (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt)) ((X.data.splitAt (d + 1))[i : (s.take (d + 1)).prod : s[d]].flatten)⟩

/-- [select](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.select.html) uses the same axis selection as `Tensor.select`, indexed by `Fin`. -/
def NDArray.select (X : NDArray α s) (d : Fin s.length) (i : Fin s[d]) :
  NDArray α (s.eraseIdx d) :=
  ⟨cast (congrArg (fun k => Fin k → α) (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt))
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (d + 1)) ⟨i, (s.take (d + 1)).prod, s[d]⟩))⟩

/-- [select](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.select.html) on Torch
coordinates, removing axis `d` after fixing its index to `i`. -/
def Torch.Tensor.select {α : Type _} {s : List ℕ} (X : Torch.Tensor α s)
  (d : Fin s.length) (i : Fin s[d]) : Torch.Tensor α (s.eraseIdx d) :=
  let v := X.data ∘ s.equivFin.symm
  let r := (v.splitAt (d + 1)).getSliceFin ⟨i, (s.take (d + 1)).prod, s[d]⟩
  have h := MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp d.isLt i.isLt
  ⟨r.flatten ∘ Fin.cast h.symm ∘ (s.eraseIdx d).equivFin⟩
