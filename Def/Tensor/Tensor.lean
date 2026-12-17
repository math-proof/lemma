module
public import Structure.Data.Tensor.Defs
@[expose] public section


/--
Elementwise ReLU over a tensor.
[relu](https://pytorch.org/docs/stable/generated/torch.nn.functional.relu.html)
-/
def Tensor.relu [Zero α] [Max α] (X : Tensor α s) : Tensor α s :=
  ⟨X.data.map fun x => max x 0⟩
