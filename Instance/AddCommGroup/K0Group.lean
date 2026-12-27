module
public import Theorem.v1.Atlas.TensorCategories.code.K0Bimodule
@[expose] public section


namespace FusionRing.K0Group

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)
variable {R : FusionRing ι}

/-- `K₀(R)` is an additive abelian group with componentwise operations. -/
instance instAddCommGroup : AddCommGroup (K0Group R) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by ext k; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp
  nsmul_succ n a := by ext k; dsimp only [NSMul.toSMul, HSMul.hSMul, SMul.smul]; simp [add_mul, add_comm]
  add_comm a b := by ext k; simp [add_comm]
  neg_add_cancel a := by ext k; simp
  sub_eq_add_neg a b := by ext k; simp [sub_eq_add_neg]
  zsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := by ext k; change (0 : ℤ) * a.coeff k = 0; simp
  zsmul_succ' n a := by
    ext k
    change (Int.ofNat n.succ) * a.coeff k = (Int.ofNat n) * a.coeff k + a.coeff k
    simp only [Int.ofNat_eq_coe, Nat.cast_succ]
    ring
  zsmul_neg' n a := by
    ext k
    show Int.negSucc n • a.coeff k = -((↑(n + 1) : ℤ) • a.coeff k)
    simp [Int.negSucc_eq, Nat.cast_succ]
    ring

end

end FusionRing.K0Group
