module
public import Instance.Coe.Matrix_Fin.Tensor
public import Instance.Coe.Tensor.Matrix_Fin
public import Def.Function_Matrix_Fin.Matrix_Fin
public import Def.ListNat.SimeqSize_FinProd
public import Structure.Data.Tensor.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Def.Tensor.Tensor
public import Def.Tensor.Tensor.FunctionIntFunction_Bool.Int
@[expose] public section


/--
[sympy.MatPow](https://github.com/sympy/sympy/blob/master/sympy/matrices/expressions/matpow.py)

[Matrix power](https://docs.pytorch.org/docs/stable/generated/torch.linalg.matrix_power.html) `X ^ d` with integer exponent `d`:
- `d = 0`: `X ^ 0 = eye n`, unconditionally (mirrors Lean's `0 ^ 0 = 1`)
- `d > 0`: `X ^ d = X ⬝ᵥ ⋯ ⬝ᵥ X` (`d` factors)
- `d < 0`: `X ^ d = X.inv ⬝ᵥ ⋯ ⬝ᵥ X.inv` (`-d` factors)
-/
noncomputable def Tensor.MatPow [CommRing α] [CharZero α] (X : Tensor α [n, n]) (d : ℤ) : Tensor α [n, n] :=
  if d ≥ 0 then
    Function.matProd (n := n) (α := α) (m := d.toNat) (fun _ => X)
  else
    Function.matProd (n := n) (α := α) (m := (-d).toNat) (fun _ => X.inv)

/-- [Matrix power](https://docs.pytorch.org/docs/stable/generated/torch.linalg.matrix_power.html) for a flat array. -/
noncomputable def NDArray.MatPow [CommRing α] [CharZero α] (X : NDArray α [n, n]) (d : ℤ) : NDArray α [n, n] :=
  if d ≥ 0 then
    Function.matProd (n := n) (α := α) (m := d.toNat) (fun _ => X)
  else
    Function.matProd (n := n) (α := α) (m := (-d).toNat) (fun _ => X.inv)

/-- [Matrix power](https://docs.pytorch.org/docs/stable/generated/torch.linalg.matrix_power.html) of a square Torch tensor. -/
noncomputable def Torch.Tensor.MatPow {α : Type _} {n : ℕ} [CommRing α] [CharZero α]
  (X : Torch.Tensor α [n, n]) (d : ℤ) : Torch.Tensor α [n, n] :=
  let A : Matrix (Fin n) (Fin n) α := X
  if d ≥ 0 then
    Function.matProd (m := d.toNat) (fun _ => A)
  else
    Function.matProd (m := (-d).toNat) (fun _ => A⁻¹)

/--
[torch.tril](https://docs.pytorch.org/docs/stable/generated/torch.tril.html)
-/
def Tensor.tril [Zero α] (X : Tensor α s) (d : ℤ) : Tensor α s := X.masked_fill d (· > ·)

/-- [torch.tril](https://docs.pytorch.org/docs/stable/generated/torch.tril.html) for `NDArray`. -/
def NDArray.tril [Zero α] (X : NDArray α s) (d : ℤ) : NDArray α s :=
  X.masked_fill d (· > ·)

/-- [torch.tril](https://docs.pytorch.org/docs/stable/generated/torch.tril.html) for `Torch.Tensor`. -/
def Torch.Tensor.tril [Zero α] (X : Torch.Tensor α s) (d : ℤ) : Torch.Tensor α s :=
  X.masked_fill d (· > ·)

/--
[torch.triu](https://docs.pytorch.org/docs/stable/generated/torch.triu.html)
-/
def Tensor.triu [Zero α] (X : Tensor α s) (d : ℤ) : Tensor α s := X.masked_fill d (· < ·)

/-- [torch.triu](https://docs.pytorch.org/docs/stable/generated/torch.triu.html) for `NDArray`. -/
def NDArray.triu [Zero α] (X : NDArray α s) (d : ℤ) : NDArray α s :=
  X.masked_fill d (· < ·)

/-- [torch.triu](https://docs.pytorch.org/docs/stable/generated/torch.triu.html) for `Torch.Tensor`. -/
def Torch.Tensor.triu [Zero α] (X : Torch.Tensor α s) (d : ℤ) : Torch.Tensor α s :=
  X.masked_fill d (· < ·)
