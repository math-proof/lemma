module

public import Def.Data.Tensor.Defs.Part4
public import Def.Data.Vector.Basic.Part2
public import Theorem.List.MulLengthSlice.eq.ProdEraseIdx.of.GtGet.GtLength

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
  let Xt : Tensor α s := ⟨List.Vector.ofFn X.data⟩
  ⟨fun j => (Xt.select offset i).data.get j⟩

