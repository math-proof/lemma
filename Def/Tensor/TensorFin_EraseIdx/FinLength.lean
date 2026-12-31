module
public import Def.Tensor.Tensor_EraseIdx.Nat.Function_Function_Prop
public import Def.Tensor.TensorFin_EraseIdx.FinLength.Function_Function_Prop
public import Instance.Data.Tensor.Tensor
public import Instance.Data.Vector.Functions
@[expose] public section


/--
Returns the indices of the maximum value of a tensor along `dim`.
[argmax](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmax.html)
-/
def Tensor.argmax [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (dim : Fin s.length) : Tensor (Fin s[dim]) (s.eraseIdx dim) :=
  X.argAminmax LT.lt dim

/-- Return the indices of the maximum values along `dim`, as in
[PyTorch argmax](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmax.html). -/
def NDArray.argmax [NeZero s.prod] [LT α] [DecidableLT α]
    (X : NDArray α s) (dim : Fin s.length) :
    NDArray (Fin s[dim]) (s.eraseIdx dim) :=
  X.argAminmax LT.lt dim

/--
Returns the indices of the minimum value of a tensor along `dim`.
[argmin](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmin.html)
-/
def Tensor.argmin [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (dim : Fin s.length) : Tensor (Fin s[dim]) (s.eraseIdx dim) :=
  X.argAminmax GT.gt dim

/-- Return the indices of the minimum values along `dim`, as in
[PyTorch argmin](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmin.html). -/
def NDArray.argmin [NeZero s.prod] [LT α] [DecidableLT α]
    (X : NDArray α s) (dim : Fin s.length) :
    NDArray (Fin s[dim]) (s.eraseIdx dim) :=
  X.argAminmax GT.gt dim
