module
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor_EraseIdx.Nat.Function_Function_Prop
public import Def.Tensor.TensorFin_EraseIdx.FinLength.Function_Function_Prop
public import Instance.Data.Vector.Functions
open Tensor


public section

/--
Reduces the tensor along `dim` by taking the minimum value.
[min](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.min.html)
-/
def Tensor.min [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (dim : ℕ := s.length - 1) : Tensor α (s.eraseIdx dim) :=
  X.aminmax GT.gt dim

/-- Same minimum reduction as `Tensor.min`, for `NDArray`. -/
def NDArray.min [NeZero s.prod] [LT α] [DecidableLT α] (X : NDArray α s) (dim : ℕ := s.length - 1) : NDArray α (s.eraseIdx dim) :=
  X.aminmax GT.gt dim

