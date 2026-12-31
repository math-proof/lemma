module
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
public import Def.FunctionFinProd.FunctionFinProdAppend_Rotate_SubMin_Length_1.Nat
@[expose] public section
open Bool Nat Int List Lean Tensor


def Tensor.permuteTail (X : Tensor α s) (size : ℕ) : Tensor α (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)) :=
  let data : List.Vector (List.Vector α ((s.drop (s.length - size)).rotate (size ⊓ s.length - 1)).prod) (s.take (s.length - size)).prod := (X.data.splitAt (s.length - size)).map fun data =>
    let X : Tensor _ (s.drop (s.length - size)) := ⟨data⟩
    (X.rotate (size ⊓ s.length - 1)).data
  ⟨cast (by simp_all) data.flatten⟩

/-- The `NDArray` counterpart of `Tensor.permuteTail`, acting directly on flat function data. -/
def NDArray.permuteTail (X : NDArray α s) (size : ℕ) :
    NDArray α (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)) :=
  let data := (X.data.splitAt (s.length - size)).map fun data =>
    let row : NDArray α (s.drop (s.length - size)) := ⟨data⟩
    (row.rotate (size ⊓ s.length - 1)).data
  ⟨cast (by simp) data.flatten⟩

/-- Rotate the last `size` axes one place right using row-major indexing. -/
def Torch.Tensor.permuteTail {α : Type _} {s : List Nat} (X : Torch.Tensor α s) (size : ℕ) :
    Torch.Tensor α (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)) :=
  ⟨(X.data ∘ s.equivFin.symm).permuteTail size ∘
    (s.take (s.length - size) ++ (s.drop (s.length - size)).rotate (size ⊓ s.length - 1)).equivFin⟩
