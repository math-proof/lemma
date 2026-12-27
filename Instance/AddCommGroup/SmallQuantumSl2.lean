module
public import Theorem.v1.Atlas.TensorCategories.code.QuantumSl2Concrete
@[expose] public section


namespace SmallQuantumSl2

section

variable {n : ℕ} {k : Type*} [Field k]

/-- Componentwise additive abelian group structure. -/
noncomputable instance : AddCommGroup (SmallQuantumSl2 n k) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  neg_add_cancel a := by ext i; simp
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]
  nsmul := fun m a => ⟨fun i => m • a.coeff i⟩
  nsmul_zero a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp
  nsmul_succ m a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [add_mul, add_comm]
  zsmul := fun m a => ⟨fun i => m • a.coeff i⟩
  zsmul_zero' a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp
  zsmul_succ' m a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [add_mul, add_comm]
  zsmul_neg' m a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [Int.negSucc_eq]; ring

end

end SmallQuantumSl2
