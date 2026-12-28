module
public import Instance.AddCommGroup.SI_dimensions
public import Instance.SMul.Rat.SI_dimensions
@[expose] public section


instance SI_dimensions.instModule : Module ℚ SI_dimensions where
  one_smul d := by
    ext <;> simp [HSMul.hSMul, SMul.smul]
  mul_smul q₁ q₂ d := by
    ext <;> simp [HSMul.hSMul, SMul.smul, mul_assoc]
  smul_add q d₁ d₂ := by
    ext <;> simp [HSMul.hSMul, SMul.smul, HAdd.hAdd, Add.add] <;> simp [Rat.add_eq, mul_add]
  smul_zero q := by
    ext <;> simp [HSMul.hSMul, SMul.smul, zero_eq]
  add_smul d₁ d₂ q := by
    ext <;> simp [HAdd.hAdd, Add.add, HSMul.hSMul, SMul.smul] <;> simp [Rat.add_eq, add_mul]
  zero_smul d := by
    ext <;> simp [HSMul.hSMul, SMul.smul, zero_eq]
