module
public import Instance.AddCommGroup.SmallQuantumSl2
@[expose] public section


namespace SmallQuantumSl2

section

variable {n : ℕ} {k : Type*} [Field k]

/-- Componentwise `k`-module structure. -/
noncomputable instance : Module k (SmallQuantumSl2 n k) where
  one_smul a := by ext i; simp
  mul_smul r s a := by ext i; simp [mul_assoc]
  smul_zero r := by ext i; simp
  smul_add r a b := by ext i; simp [mul_add]
  add_smul r s a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

end

end SmallQuantumSl2
