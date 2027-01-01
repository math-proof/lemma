module
public import Def.Tensor.Tensor_EraseIdx.Nat.Function_Function_Prop
public import Def.Tensor.TensorFin_EraseIdx.FinLength.Function_Function_Prop
public import Instance.Data.Tensor.Tensor
public import Instance.Data.Vector.Functions
@[expose] public section


/--
Returns the indices of the maximum value of a tensor along `d`.
[argmax](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmax.html)
-/
def Tensor.argmax [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : Fin s.length) : Tensor (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax LT.lt d

/-- Return the indices of the maximum values along `d`, as in
[PyTorch argmax](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmax.html). -/
def NDArray.argmax [NeZero s.prod] [LT α] [DecidableLT α]
  (X : NDArray α s) (d : Fin s.length) :
  NDArray (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax LT.lt d

/-- Return the indices of the maximum values along axis `d` of a Torch tensor.
[PyTorch argmax](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmax.html) -/
def Torch.Tensor.argmax {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
  (X : Torch.Tensor α s) (d : Fin s.length) :
  Torch.Tensor (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax LT.lt d

/--
Returns the indices of the minimum value of a tensor along `d`.
[argmin](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmin.html)
-/
def Tensor.argmin [NeZero s.prod] [LT α] [DecidableLT α] (X : Tensor α s) (d : Fin s.length) : Tensor (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax GT.gt d

/-- Return the indices of the minimum values along `d`, as in
[PyTorch argmin](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmin.html). -/
def NDArray.argmin [NeZero s.prod] [LT α] [DecidableLT α]
  (X : NDArray α s) (d : Fin s.length) :
  NDArray (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax GT.gt d

/-- Return the indices of the minimum values along axis `d` of a Torch tensor.
[PyTorch argmin](https://docs.pytorch.org/docs/stable/generated/torch.Tensor.argmin.html) -/
def Torch.Tensor.argmin {α : Type _} {s : List Nat} [NeZero s.prod] [LT α] [DecidableLT α]
  (X : Torch.Tensor α s) (d : Fin s.length) :
  Torch.Tensor (Fin s[d]) (s.eraseIdx d) :=
  X.argAminmax GT.gt d
