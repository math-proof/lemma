module

public import Mathlib.Data.Matrix.Mul
public import Def.Data.Vector.Basic

@[expose] public section

open Matrix

/-- Matrix product across contracted inner axes whose `Fin` lengths need only agree
propositionally: both inner axes are resized (repeat and zero-pad) to `m ⊔ m'` before
the dot product, as `Tensor.einsum` does. Outer dimensions are preserved, so `l' = l`
and `n' = n`. Low priority, so Mathlib's homogeneous matrix multiplication still wins
whenever `m` and `m'` unify. -/
instance (priority := low) instHMulMatrixFinMax
    {l m m' n : ℕ} {α : Type*} [Mul α] [AddCommMonoid α] :
    HMul (Matrix (Fin l) (Fin m) α) (Matrix (Fin m') (Fin n) α)
      (Matrix (Fin l) (Fin n) α) where
  hMul A B := fun i k =>
    Function.resize (A i) (m ⊔ m') ⬝ᵥ Function.resize (fun j => B j k) (m ⊔ m')
