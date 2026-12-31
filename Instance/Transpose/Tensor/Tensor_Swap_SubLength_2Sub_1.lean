module
public import Class.Transpose
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Data.Vector.Basic.Part2
public import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
public import Def.Tensor.Tensor_Swap_SubLength_2Sub_1


@[expose] public section


/-- Swap the last two axes of a tensor. -/
instance instTransposeTensor {α : Type*} {s : List ℕ} :
    Transpose (Tensor α s) (Tensor α (s.swap (s.length - 2) (s.length - 1))) where
  transpose := Tensor.T
