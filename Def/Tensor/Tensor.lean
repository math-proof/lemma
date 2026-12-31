module
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor.Function
public import Class.Analysis.SpecialFunctions.Trigonometric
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

/--
[cos](https://pytorch.org/docs/stable/generated/torch.Tensor.cos.html)
Elementwise cosine. Available for `Tensor ℝ s` and `Tensor ℂ s` via `Cos`.
-/
def Tensor.cos [Cos α] (x : Tensor α s) : Tensor α s :=
  x.map Cos.cos

def NDArray.cos [Cos α] (x : NDArray α s) : NDArray α s :=
  x.map Cos.cos

/-- Apply cosine to every entry without changing the tensor shape. -/
def Torch.Tensor.cos {α : Type _} {s : List Nat} [Cos α] (x : Torch.Tensor α s) :
    Torch.Tensor α s :=
  x.map Cos.cos

/--
[cot](https://pytorch.org/docs/stable/generated/torch.Tensor.cot.html)
Elementwise cotangent. Available for `Tensor ℝ s` and `Tensor ℂ s` via `Cot`.
-/
def Tensor.cot [Cot α] (x : Tensor α s) : Tensor α s :=
  x.map Cot.cot

def NDArray.cot [Cot α] (x : NDArray α s) : NDArray α s :=
  x.map Cot.cot

/-- Apply cotangent to every entry without changing the tensor shape. -/
def Torch.Tensor.cot {α : Type _} {s : List Nat} [Cot α] (x : Torch.Tensor α s) :
    Torch.Tensor α s :=
  x.map Cot.cot
