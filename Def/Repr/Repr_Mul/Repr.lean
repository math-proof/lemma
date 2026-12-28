module
public import Mathlib.RingTheory.HopfAlgebra.Basic
@[expose] public section


/-- Sigma-notation representative of `Δ(a * b)` obtained by multiplying termwise the
representatives of `Δ(a)` and `Δ(b)`. -/
def Coalgebra.Repr.mulRepr {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A]
    [HopfAlgebra R A] {a b : A} {ι κ : Type*} (ra : Coalgebra.Repr R a ι)
    (rb : Coalgebra.Repr R b κ) :
    Coalgebra.Repr R (a * b) (ι × κ) := {
  index := ra.index ×ˢ rb.index
  left := fun ⟨i, j⟩ => ra.left i * rb.left j
  right := fun ⟨i, j⟩ => ra.right i * rb.right j
  eq := by
    rw [Bialgebra.comul_mul, ← ra.eq, ← rb.eq, Finset.sum_mul, Finset.sum_product]
    congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
}
