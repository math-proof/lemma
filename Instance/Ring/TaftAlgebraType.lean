module
public import Theorem.v1.Atlas.TensorCategories.code.TaftConcrete.Part2
public import Instance.AddCommGroup.TaftAlgebraType
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}
variable [Fact (q ^ n = 1)]

/-- The Taft algebra is a ring under the convolution multiplication and additive group
structure. -/
noncomputable instance : Ring (TaftAlgebraType n q k) where
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul a := by ext m; simp [zero_mul, Finset.sum_const_zero]
  mul_zero a := by ext m; simp [mul_zero, Finset.sum_const_zero]
  natCast_zero := by ext m; simp
  natCast_succ c := by ext m; simp; split <;> simp
  intCast_ofNat c := by ext m; simp
  intCast_negSucc c := by ext m; simp [Int.negSucc_eq]; split <;> simp

end

end TaftAlgebraType
