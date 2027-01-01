module
public import Instance.Coe.Matrix_Fin.Tensor
public import Instance.Coe.Tensor.Matrix_Fin
public import Def.Function_Matrix_Fin.Matrix_Fin
public import Def.Data.Tensor.Inv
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
