module

public import Instance.Coe.Matrix_Fin.Tensor
public import Instance.Coe.Tensor.Matrix_Fin
public import Def.ListNat.ListNat.ListNat
public import Instance.LinearAlgebra.Matrix.Matmul
public import Notation.Data.Dot
public import Def.Function_Matrix_Fin.Matrix_Fin
public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander
public import Def.ListNat.SimeqSize_FinProd
public import Structure.Data.Tensor.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Def.Tensor.Tensor.Int
@[expose] public section

noncomputable instance [CommRing α] [CharZero α] : HPow (Tensor α [m, m]) Int (Tensor α [m, m]) := ⟨Tensor.MatPow⟩

noncomputable instance [CommRing α] [CharZero α] : HPow (NDArray α [m, m]) Int (NDArray α [m, m]) := ⟨NDArray.MatPow⟩

