module
public import Theorem.NumberTheory.NumberField.RayClass.Modulus.Part2
@[expose] public section


namespace NumberField.Modulus

section

variable {K : Type*} [Field K] [NumberField K]

noncomputable instance : CommMonoid (Modulus K) where
  one_mul m := by ext <;> simp [Finset.empty_union]
  mul_one m := by ext <;> simp [Finset.union_empty]
  mul_assoc m n p := by ext <;> simp [mul_assoc, Finset.union_assoc]
  mul_comm m n := by ext <;> simp [mul_comm, Finset.union_comm]

end

end NumberField.Modulus
