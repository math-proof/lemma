module
public import Mathlib.RingTheory.HopfAlgebra.Basic
@[expose] public section
open Coalgebra HopfAlgebra WithConv LinearMap
open scoped TensorProduct


/-- The "antimultiplication" map `A ⊗ A → A` in the general (possibly noncommutative) case,
defined as `μ ∘ τ ∘ (S ⊗ S)` where `τ` is the tensor swap. Sends `a ⊗ b` to `S(b) S(a)`. -/
def HopfAlgebra.antimul {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A]
    [HopfAlgebra R A] : A ⊗[R] A →ₗ[R] A :=
  { toFun := fun x =>
      mul' R A ((TensorProduct.comm R A A)
        ((TensorProduct.map (antipode R) (antipode R)) x))
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp }
