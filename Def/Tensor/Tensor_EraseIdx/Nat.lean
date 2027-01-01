module
public import Structure.Data.Tensor.Defs
public import Def.FunctionFinProd.FunctionFinProdEraseIdx.Nat
public import Def.ListNat.SimeqSize_FinProd
public import Def.Tensor.Tensor_EraseIdx.Nat.Function_Function_Prop
public import Def.Tensor.Tensor
public import Instance.HDiv.Tensor.Type.Tensor
@[expose] public section


/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
use (X.sum d).keepdim to keep the dimension
-/
def Tensor.sum [Add α] [Zero α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  ⟨cast (by simp; grind) ((X.data.splitAt d).map fun x => (x.splitAt 1).sum).flatten⟩

/--
[torch.sum](https://docs.pytorch.org/docs/stable/generated/torch.sum.html)
-/
def NDArray.sum [Add α] [Zero α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  ⟨X.data.sumAxis d⟩

/-- Sum along one axis, defaulting to the last axis. Beyond the last axis,
use a singleton sum (`x + 0`) to match the other tensor implementations. -/
def Torch.Tensor.sum {α : Type _} {s : List Nat} [Add α] [Zero α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  ⟨(X.data ∘ s.equivFin.symm).sumAxis d ∘ (s.eraseIdx d).equivFin⟩

/--
[torch.mean](https://docs.pytorch.org/docs/stable/generated/torch.mean.html)
Compute the mean along axis `d`, defaulting to the last axis.
use (X.mean d).keepdim to keep the dimension
-/
def Tensor.mean [Add α] [Zero α] [Div α] [NatCast α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  let size := if h_d : d < s.length then s.get ⟨d, h_d⟩ else 1
  X.sum d / (size : α)

/-- Same mean reduction as `Tensor.mean`, for `NDArray`. -/
def NDArray.mean [Add α] [Zero α] [Div α] [NatCast α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  let size := if h_d : d < s.length then s.get ⟨d, h_d⟩ else 1
  X.sum d / (size : α)

/-- Same mean reduction as `Tensor.mean`, for `Torch.Tensor`. -/
def Torch.Tensor.mean {α : Type _} {s : List Nat} [Add α] [Zero α] [Div α] [NatCast α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.toNDArray.mean d |>.toTorch

/--
Reduces the tensor along `d` by taking the maximum value.
[max](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.max.html)
-/
def Tensor.max [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/-- Same maximum reduction as `Tensor.max`, for `NDArray`. -/
def NDArray.max [NeZero s.prod] [LT α] [DecidableLT α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/-- Reduce along axis `d` by taking the maximum, defaulting to the last axis. -/
def Torch.Tensor.max {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.aminmax LT.lt d

/--
Reduces the tensor along `d` by taking the minimum value.
[min](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.min.html)
-/
def Tensor.min [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : ℕ := s.length - 1) : Tensor α (s.eraseIdx d) :=
  X.aminmax GT.gt d

/-- Same minimum reduction as `Tensor.min`, for `NDArray`. -/
def NDArray.min [NeZero s.prod] [LT α] [DecidableLT α] (X : NDArray α s) (d : ℕ := s.length - 1) : NDArray α (s.eraseIdx d) :=
  X.aminmax GT.gt d

/-- Reduce along axis `d` by taking the minimum, defaulting to the last axis. -/
def Torch.Tensor.min {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
    (X : Torch.Tensor α s) (d : Nat := s.length - 1) : Torch.Tensor α (s.eraseIdx d) :=
  X.aminmax GT.gt d
