module

public import Instance.Data.Tensor.Tensor

@[expose] public section

open scoped Matrix


/--
Convert a rank-2 `Tensor` to a mathlib `Matrix` of scalar tensors.

Mirrors [sympy.Matrix](https://github.com/sympy/sympy/blob/master/sympy/matrices/dense.py#L144).
-/
def Tensor.toMatrix (X : Tensor α [m, n]) : Matrix (Fin m) (Fin n) (Tensor α []) :=
  fun i j => X[i.val, j.val]

/--
Convert a rank-2 `NDArray` to a mathlib `Matrix` of scalar NDArrays,
reading the underlying data directly in row-major order.
-/
def NDArray.toMatrix (X : NDArray α [m, n]) : Matrix (Fin m) (Fin n) (NDArray α []) :=
  fun i j =>
    ⟨fun _ => X.data ⟨i.val * n + j.val, by
      have h : i.val * n + j.val < (i.val + 1) * n := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left j.isLt _
      have h' : (i.val + 1) * n ≤ m * n :=
        Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
      simpa [List.prod_cons] using Nat.lt_of_lt_of_le h h'⟩⟩


