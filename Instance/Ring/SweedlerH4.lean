module
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerConcrete.Part2
public import Instance.AddCommGroup.SweedlerH4
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is a (noncommutative) ring with multiplication given by the basis structure
constants `basisMul`. -/
noncomputable instance : Ring (SweedlerH4 k) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul a := by ext m; simp [zero_mul, Finset.sum_const_zero]
  mul_zero a := by ext m; simp [mul_zero, Finset.sum_const_zero]
  natCast_zero := by ext m; simp
  natCast_succ n := by ext m; simp; split <;> simp
  intCast_ofNat n := by ext m; simp
  intCast_negSucc n := by ext m; simp [Int.negSucc_eq]; split <;> simp

end

end SweedlerH4
