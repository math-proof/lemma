module
public import Structure.Data.Tensor.Defs
public import Def.ListNat.SimeqSize_FinProd
@[expose] public section


/--
Elementwise ReLU over a tensor.
[relu](https://pytorch.org/docs/stable/generated/torch.nn.functional.relu.html)
-/
def Tensor.relu [Zero α] [Max α] (X : Tensor α s) : Tensor α s :=
  ⟨X.data.map fun x => max x 0⟩

/-- View a flat array using one coordinate per axis. -/
def NDArray.toTorch {α : Type*} {s : List Nat} (x : NDArray α s) : Torch.Tensor α s :=
  ⟨fun i => x.data (List.equivFin s i)⟩

/-- View a tensor using a single row-major index. -/
def Torch.Tensor.toNDArray {α : Type*} {s : List Nat} (x : Torch.Tensor α s) : NDArray α s :=
  ⟨fun i => x.data ((List.equivFin s).symm i)⟩
