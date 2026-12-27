module
public import Theorem.v1.Atlas.TensorCategories.code.TaftConcrete
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}
variable [Fact (q ^ n = 1)]

/-- The Taft algebra is an additive abelian group under pointwise operations on coefficients. -/
noncomputable instance : AddCommGroup (TaftAlgebraType n q k) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  neg_add_cancel a := by ext i; simp
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]
  nsmul := fun c a => ⟨fun i => c • a.coeff i⟩
  nsmul_zero a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp
  nsmul_succ c a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [add_mul, add_comm]
  zsmul := fun c a => ⟨fun i => c • a.coeff i⟩
  zsmul_zero' a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp
  zsmul_succ' c a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [add_mul, add_comm]
  zsmul_neg' c a := by ext i; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [Int.negSucc_eq]; ring

end

end TaftAlgebraType
