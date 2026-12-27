module
public import Instance.AddCommGroup.TaftAlgebraType
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}
variable [Fact (q ^ n = 1)]

/-- `k`-module structure on the Taft algebra via pointwise scalar multiplication of
coefficients. -/
noncomputable instance : Module k (TaftAlgebraType n q k) where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

end

end TaftAlgebraType
