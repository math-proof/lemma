module

public import Def.Algebra.BigOperators.Products
public import Syntax.Data.Tensor.Stack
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
    Tensor.matProd d.toNat (fun _ => X)
  else
    Tensor.matProd (-d).toNat (fun _ => X.inv)

/-- Same integer matrix power as `Tensor.MatPow`, for `NDArray`. -/
noncomputable def NDArray.MatPow [CommRing α] [CharZero α] (X : NDArray α [n, n]) (d : Int) : NDArray α [n, n] :=
  if d ≥ 0 then
    NDArray.matProd d.toNat (fun _ => X)
  else
    NDArray.matProd (-d).toNat (fun _ => X.inv)


