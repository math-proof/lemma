module

public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Lemma.List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength

@[expose] public section
open List Tensor


/--
[select](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.select.html)
-/
def Tensor.select (X : Tensor α s) (offset : Fin s.length) (i : Fin s[offset]) : Tensor α (s.eraseIdx offset) :=
  ⟨cast (congrArg (List.Vector α) (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp offset.isLt i.isLt)) ((X.data.splitAt (offset + 1))[i : (s.take (offset + 1)).prod : s[offset]].flatten)⟩

/-- Same axis selection as `Tensor.select`, indexed by `Fin`. -/
def NDArray.select (X : NDArray α s) (offset : Fin s.length) (i : Fin s[offset]) :
    NDArray α (s.eraseIdx offset) :=
  ⟨cast (congrArg (fun k => Fin k → α) (MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength.simp offset.isLt i.isLt))
    (Function.flatten (Function.getSliceFin (Function.splitAt X.data (offset + 1)) ⟨i, (s.take (offset + 1)).prod, s[offset]⟩))⟩

