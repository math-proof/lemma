module
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor.Function
public import Class.Analysis.SpecialFunctions.Trigonometric
public import Def.Data.Vector.Functions
@[expose] public section


/--
Elementwise ReLU over a tensor.
[relu](https://pytorch.org/docs/stable/generated/torch.nn.functional.relu.html)
-/
def Tensor.relu [Zero α] [Max α] (X : Tensor α s) : Tensor α s :=
  ⟨X.data.map fun x => max x 0⟩

/-- Apply [ReLU](https://docs.pytorch.org/docs/stable/generated/torch.nn.functional.relu.html) to each flat array entry. -/
def NDArray.relu [Zero α] [Max α] (X : NDArray α s) : NDArray α s :=
  X.map fun x => max x 0

/-- Apply [ReLU](https://docs.pytorch.org/docs/stable/generated/torch.nn.functional.relu.html) at each tensor coordinate. -/
def Torch.Tensor.relu {α : Type _} {s : List ℕ} [Zero α] [Max α] (X : Torch.Tensor α s) : Torch.Tensor α s :=
  X.map fun x => max x 0

/-- View a flat array using one coordinate per axis. -/
def NDArray.toTorch {α : Type*} {s : List Nat} (x : NDArray α s) : Torch.Tensor α s :=
  ⟨fun i => x.data (s.equivFin i)⟩

/-- View a tensor using a single row-major index. -/
def Torch.Tensor.toNDArray {α : Type*} {s : List Nat} (x : Torch.Tensor α s) : NDArray α s :=
  ⟨fun i => x.data (s.equivFin.symm i)⟩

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

/-- Apply [tangent](https://docs.pytorch.org/docs/stable/generated/torch.tan.html) elementwise. -/
def Tensor.tan [Tan α] (x : Tensor α s) : Tensor α s :=
  x.map Tan.tan

/-- Apply [tangent](https://docs.pytorch.org/docs/stable/generated/torch.tan.html) to each flat array entry. -/
def NDArray.tan [Tan α] (x : NDArray α s) : NDArray α s :=
  x.map Tan.tan

/-- Apply [tangent](https://docs.pytorch.org/docs/stable/generated/torch.tan.html) at each Torch tensor coordinate. -/
def Torch.Tensor.tan {α : Type _} {s : List Nat} [Tan α] (x : Torch.Tensor α s) : Torch.Tensor α s :=
  x.map Tan.tan

/-- Apply [sine](https://docs.pytorch.org/docs/stable/generated/torch.sin.html) elementwise. -/
def Tensor.sin [Sin α] (x : Tensor α s) : Tensor α s :=
  x.map Sin.sin

/-- Apply [sine](https://docs.pytorch.org/docs/stable/generated/torch.sin.html) to each flat array entry. -/
def NDArray.sin [Sin α] (x : NDArray α s) : NDArray α s :=
  x.map Sin.sin

/-- Apply [sine](https://docs.pytorch.org/docs/stable/generated/torch.sin.html) at each Torch tensor coordinate. -/
def Torch.Tensor.sin {α : Type _} {s : List Nat} [Sin α] (x : Torch.Tensor α s) : Torch.Tensor α s :=
  x.map Sin.sin

/-- Apply [sigmoid](https://docs.pytorch.org/docs/stable/generated/torch.sigmoid.html) elementwise. -/
def Tensor.sigmoid [Exp α] (x : Tensor α s) : Tensor α s :=
  ⟨x.data.sigmoid⟩

/-- Apply [sigmoid](https://docs.pytorch.org/docs/stable/generated/torch.sigmoid.html) to each flat array entry. -/
def NDArray.sigmoid [Exp α] (x : NDArray α s) : NDArray α s :=
  ⟨x.data.sigmoid⟩

/-- Apply [sigmoid](https://docs.pytorch.org/docs/stable/generated/torch.sigmoid.html) at each Torch tensor coordinate. -/
def Torch.Tensor.sigmoid {α : Type _} {s : List ℕ} [Exp α] (x : Torch.Tensor α s) : Torch.Tensor α s :=
  x.map fun a => 1 / (1 + Exp.exp (-a))
