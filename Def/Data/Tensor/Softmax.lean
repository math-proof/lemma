module

public import Instance.Data.Tensor.Exp
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Init.Data.List.Nat.Prod
public import Def.Tensor.Tensor_EraseIdx.Nat
public import Instance.Data.Tensor.Tensor
public import Lemma.Nat.NotLt.is.Ge
public import Lemma.List.Lt_LengthInsertIdxEraseIdx.GtLength
public import Lemma.List.EqEraseIdx.LeLength
public import Def.Tensor_EraseIdx.Tensor

@[expose] public section

open Tensor


/--
[softmax](https://pytorch.org/docs/stable/generated/torch.nn.functional.softmax.html)
-/
def Tensor.softmax [Exp α] (x : Tensor α s) (dim : ℕ := s.length - 1) : Tensor α s :=
  let x_exp := Exp.exp x
  x_exp / (x_exp.sum dim).keepdim

/-- Same softmax as `Tensor.softmax`, indexed directly by the flat `NDArray` data. -/
def NDArray.softmax [Exp α] (x : NDArray α s) (dim : ℕ := s.length - 1) : NDArray α s :=
  let x_exp := Exp.exp x
  x_exp / (x_exp.sum dim).keepdim

