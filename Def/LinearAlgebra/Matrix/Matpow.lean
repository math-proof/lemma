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
public import Def.Data.Tensor.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/--
[sympy.MatPow](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/matpow.py)

matrix power `X ^ d` with integer exponent `d`:
- `d = 0`: `X ^ 0 = eye n`, unconditionally (mirrors Lean's `0 ^ 0 = 1`)
- `d > 0`: `X ^ d = X ⬝ᵥ ⋯ ⬝ᵥ X` (`d` factors)
- `d < 0`: `X ^ d = X.inv ⬝ᵥ ⋯ ⬝ᵥ X.inv` (`-d` factors)
-/
noncomputable def Tensor.MatPow [CommRing α] [CharZero α] (X : Tensor α [n, n]) (d : Int) : Tensor α [n, n] :=
  if d ≥ 0 then
    Function.matProd (n := n) (α := α) (m := d.toNat) (fun _ => X)
  else
    Function.matProd (n := n) (α := α) (m := (-d).toNat) (fun _ => X.inv)

/-- Same integer matrix power as `Tensor.MatPow`, for `NDArray`. -/
noncomputable def NDArray.MatPow [CommRing α] [CharZero α] (X : NDArray α [n, n]) (d : Int) : NDArray α [n, n] :=
  if d ≥ 0 then
    Function.matProd (n := n) (α := α) (m := d.toNat) (fun _ => X)
  else
    Function.matProd (n := n) (α := α) (m := (-d).toNat) (fun _ => X.inv)


