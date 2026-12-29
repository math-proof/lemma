module

public import Instance.Coe.Matrix_Fin.Tensor
public import Instance.Coe.Tensor.Matrix_Fin
public import Def.Data.Tensor.Eye
public import Instance.LinearAlgebra.Matrix.Matmul
public import Notation.Data.Dot
public import Def.Function_Matrix_Fin.Matrix_Fin
public import Syntax.Data.Tensor.Stack
public import Def.Data.Tensor.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Def.LinearAlgebra.Matrix.Matpow
@[expose] public section

noncomputable instance [CommRing α] [CharZero α] : HPow (Tensor α [m, m]) Int (Tensor α [m, m]) := ⟨Tensor.MatPow⟩

noncomputable instance [CommRing α] [CharZero α] : HPow (NDArray α [m, m]) Int (NDArray α [m, m]) := ⟨NDArray.MatPow⟩

