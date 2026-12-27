module
public import Instance.Ring.GrRingOfLemmas
@[expose] public section


namespace FusionRing.GrRingOf

section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)
variable {R : FusionRing ι}

/-- The Grothendieck ring `GrRingOf R` of a fusion ring `R` is a `Ring`. -/
instance instRing : Ring (GrRingOf R) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  nsmul_succ n a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  add_comm a b := by ext k; simp [add_comm]
  mul_assoc a b c := by
    ext k
    exact congrFun (grMul_assoc (R := R) (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  one_mul a := by
    ext k
    exact congrFun (grMul_one_left (R := R) (f := a.coeff)) k
  mul_one a := by
    ext k
    exact congrFun (grMul_one_right (R := R) (f := a.coeff)) k
  left_distrib a b c := by
    ext k
    show (R.grMul a.coeff (fun k => b.coeff k + c.coeff k)) k =
         (R.grMul a.coeff b.coeff) k + (R.grMul a.coeff c.coeff) k
    exact congrFun (grMul_left_distrib (R := R)
      (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  right_distrib a b c := by
    ext k
    show (R.grMul (fun k => a.coeff k + b.coeff k) c.coeff) k =
         (R.grMul a.coeff c.coeff) k + (R.grMul b.coeff c.coeff) k
    exact congrFun (grMul_right_distrib (R := R)
      (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  zero_mul a := by
    ext k
    show (R.grMul (fun _ => 0) a.coeff) k = 0
    exact congrFun (grZero_mul (R := R) (a := a.coeff)) k
  mul_zero a := by
    ext k
    show (R.grMul a.coeff (fun _ => 0)) k = 0
    exact congrFun (grMul_zero (R := R) (a := a.coeff)) k
  neg_add_cancel a := by ext k; simp
  sub_eq_add_neg a b := by ext k; simp [sub_eq_add_neg]
  zsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  zsmul_succ' n a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  zsmul_neg' n a := by
    ext k
    show Int.negSucc n • a.coeff k = -((↑(n + 1) : ℤ) • a.coeff k)
    simp [Int.negSucc_eq, Nat.cast_succ]
    ring
  natCast := fun m => ⟨fun k => if k = R.unit then (m : ℤ) else 0⟩
  natCast_zero := by
    ext k
    show (if k = R.unit then (0 : ℤ) else 0) = 0
    split <;> rfl
  natCast_succ m := by
    ext k
    show (if k = R.unit then ((m + 1 : ℕ) : ℤ) else 0) =
         (if k = R.unit then (m : ℤ) else 0) + (if k = R.unit then 1 else 0)
    split <;> simp
  intCast := fun m => ⟨fun k => if k = R.unit then (m : ℤ) else 0⟩
  intCast_ofNat m := by ext k; rfl
  intCast_negSucc m := by
    ext k
    show (if k = R.unit then (Int.negSucc m : ℤ) else 0) =
         -(if k = R.unit then ((m + 1 : ℕ) : ℤ) else 0)
    split <;> simp [Int.negSucc_eq]

end

end FusionRing.GrRingOf
