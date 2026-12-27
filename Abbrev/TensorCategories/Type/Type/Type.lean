module
public import Mathlib.RingTheory.TensorProduct.Basic
@[expose] public section


namespace TensorCategories

/-- The enveloping algebra `A^e := A ⊗_k A^{op}` of a `k`-algebra `A`. -/
abbrev EnvelopingAlgebra (k : Type*) [CommRing k] (A : Type*) [Ring A] [Algebra k A] :=
  TensorProduct k A (MulOpposite A)

end TensorCategories
