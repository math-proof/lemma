module
public import Instance.AddCommGroup.SweedlerH4
@[expose] public section


namespace SweedlerH4

section

variable {k : Type*} [Field k]

/-- `SweedlerH4 k` is a `k`-module under componentwise scaling. -/
noncomputable instance : Module k (SweedlerH4 k) where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

end

end SweedlerH4
