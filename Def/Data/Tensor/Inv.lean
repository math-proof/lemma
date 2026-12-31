module

public import Instance.LinearAlgebra.Matrix.Dense
public meta import Lean
public import Instance.Data.Tensor.Tensor
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.Stack.Unexpander
public import Def.Tensor.Unexpander
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/--
matrix inverse: the adjugate divided by the determinant;
it is `0` when `det X` is not invertible.

Mirrors [sympy.Inverse](https://github.com/sympy/sympy/blob/master/sympy/matrices/inverse.py)
and Mathlib's `Matrix.inv`.
Note: `X⁻¹` remains the element-wise inverse (`Inv (Tensor α s)` instance);
use `X.inv` for the matrix inverse.
-/
noncomputable def Tensor.inv [CommRing α] (X : Tensor α [n, n]) : Tensor α [n, n] :=
  [i < n] [j < n] (X.toMatrix)⁻¹ i j

/-- Same matrix inverse as `Tensor.inv`, with entries read directly from `X.data`. -/
noncomputable def NDArray.inv [CommRing α] (X : NDArray α [n, n]) : NDArray α [n, n] :=
  ⟨fun k =>
    have hprod : [n, n].prod = n * n := by simp
    let p := (finProdFinEquiv (m := n) (n := n)).symm (Fin.cast hprod k)
    let A : Matrix (Fin n) (Fin n) α := fun i j =>
      X.data (Fin.cast hprod.symm (finProdFinEquiv (i, j)))
    A⁻¹ p.1 p.2⟩

