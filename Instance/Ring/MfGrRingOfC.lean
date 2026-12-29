module
public import Theorem.v1.Atlas.TensorCategories.code.MultifusionSemisimple
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
open Finset Complex

@[expose] public section

namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (M : MultifusionRingDef ι)

noncomputable section

namespace MfGrRingOfC

variable {M : MultifusionRingDef ι}

private lemma mfGrRingOfC_ext {a b : MfGrRingOfC M} (h : a.coeff = b.coeff) : a = b := by
  cases a; cases b; simp at h ⊢; exact h

private lemma sum_ite_mem_eq' (S : Finset ι) (g : ι → ℂ) :
    (∑ i : ι, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
  rw [← Finset.sum_filter]; congr 1; ext x; simp

private lemma mfGrMulC_assoc' (M : MultifusionRingDef ι) (a b c : ι → ℂ) :
    M.mfGrMulC (M.mfGrMulC a b) c = M.mfGrMulC a (M.mfGrMulC b c) := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  trans (∑ i : ι, ∑ j, ∑ k, ∑ m,
    a i * (b j * (c k * ((M.N i j m : ℂ) * (M.N m k l : ℂ)))))
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k; congr 1; ext m; ring
  · conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k
    simp_rw [← Finset.mul_sum]
    congr 3
    exact_mod_cast M.assoc i j k l

private lemma mfGrMulC_one_left' (M : MultifusionRingDef ι) (f : ι → ℂ) :
    M.mfGrMulC (fun k => if k ∈ M.I₀ then 1 else 0) f = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [ite_mul, one_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i
    rw [show (∑ j, (if i ∈ M.I₀ then f j * (M.N i j k : ℂ) else 0)) =
      if i ∈ M.I₀ then ∑ j, f j * (M.N i j k : ℂ) else 0
      from by split_ifs <;> simp_all]
  rw [sum_ite_mem_eq' M.I₀]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hleft : ∀ j : ι, (∑ s ∈ M.I₀, (M.N s j k : ℂ)) = if j = k then 1 else 0 := by
    intro j; exact_mod_cast M.sum_I₀_mul_left j k
  simp_rw [hleft, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma mfGrMulC_one_right' (M : MultifusionRingDef ι) (f : ι → ℂ) :
    M.mfGrMulC f (fun k => if k ∈ M.I₀ then 1 else 0) = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [show (if j ∈ M.I₀ then f i * (M.N i j k : ℂ) else 0) =
      f i * (if j ∈ M.I₀ then (M.N i j k : ℂ) else 0)
      from by split_ifs <;> simp]
  simp_rw [← Finset.mul_sum, sum_ite_mem_eq' M.I₀]
  have hright : ∀ i : ι, (∑ s ∈ M.I₀, (M.N i s k : ℂ)) = if i = k then 1 else 0 := by
    intro i; exact_mod_cast M.sum_I₀_mul_right i k
  simp_rw [hright, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma mfGrMulC_left_distrib' (M : MultifusionRingDef ι) (a b c : ι → ℂ) :
    M.mfGrMulC a (fun k => b k + c k) = fun k => M.mfGrMulC a b k + M.mfGrMulC a c k := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

private lemma mfGrMulC_right_distrib' (M : MultifusionRingDef ι) (a b c : ι → ℂ) :
    M.mfGrMulC (fun k => a k + b k) c = fun k => M.mfGrMulC a c k + M.mfGrMulC b c k := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
  simp_rw [add_mul, Finset.sum_add_distrib]

private lemma mfGrMulC_zero' (M : MultifusionRingDef ι) (a : ι → ℂ) :
    M.mfGrMulC a (fun _ => 0) = fun _ => 0 := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]; simp

private lemma mfZeroC_mul' (M : MultifusionRingDef ι) (a : ι → ℂ) :
    M.mfGrMulC (fun _ => 0) a = fun _ => 0 := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]; simp

/-- Ring structure on `MfGrRingOfC M`: coordinate-wise additive group with multiplication
given by the multifusion structure constants. -/
instance instRing : Ring (MfGrRingOfC M) where
  add_assoc a b c := by apply mfGrRingOfC_ext; funext k; simp [add_assoc]
  zero_add a := by apply mfGrRingOfC_ext; funext k; simp
  add_zero a := by apply mfGrRingOfC_ext; funext k; simp
  nsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by apply mfGrRingOfC_ext; funext k; change (0 : ℕ) • a.coeff k = 0; simp
  nsmul_succ n a := by apply mfGrRingOfC_ext; funext k; change (n + 1) • a.coeff k = n • a.coeff k + a.coeff k; simp [succ_nsmul]; ring
  add_comm a b := by apply mfGrRingOfC_ext; funext k; simp [add_comm]
  mul_assoc a b c := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC (M.mfGrMulC a.coeff b.coeff) c.coeff) k =
         (M.mfGrMulC a.coeff (M.mfGrMulC b.coeff c.coeff)) k
    rw [mfGrMulC_assoc']
  one_mul a := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC (fun k => if k ∈ M.I₀ then 1 else 0) a.coeff) k = a.coeff k
    rw [mfGrMulC_one_left']
  mul_one a := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC a.coeff (fun k => if k ∈ M.I₀ then 1 else 0)) k = a.coeff k
    rw [mfGrMulC_one_right']
  left_distrib a b c := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC a.coeff (fun k => b.coeff k + c.coeff k)) k =
         (M.mfGrMulC a.coeff b.coeff) k + (M.mfGrMulC a.coeff c.coeff) k
    rw [mfGrMulC_left_distrib']
  right_distrib a b c := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC (fun k => a.coeff k + b.coeff k) c.coeff) k =
         (M.mfGrMulC a.coeff c.coeff) k + (M.mfGrMulC b.coeff c.coeff) k
    rw [mfGrMulC_right_distrib']
  zero_mul a := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC (fun _ => 0) a.coeff) k = 0
    rw [mfZeroC_mul']
  mul_zero a := by
    apply mfGrRingOfC_ext; funext k
    show (M.mfGrMulC a.coeff (fun _ => 0)) k = 0
    rw [mfGrMulC_zero']
  neg_add_cancel a := by apply mfGrRingOfC_ext; funext k; simp
  sub_eq_add_neg a b := by apply mfGrRingOfC_ext; funext k; simp [sub_eq_add_neg]
  zsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := by apply mfGrRingOfC_ext; funext k; change (0 : ℤ) • a.coeff k = 0; simp
  zsmul_succ' n a := by
    apply mfGrRingOfC_ext; funext k
    change ((n : ℤ) + 1) • a.coeff k = (n : ℤ) • a.coeff k + a.coeff k
    rw [add_zsmul]; simp [one_zsmul]
  zsmul_neg' n a := by
    apply mfGrRingOfC_ext; funext k
    show Int.negSucc n • a.coeff k = -((↑(n + 1) : ℤ) • a.coeff k)
    simp [Int.negSucc_eq, Nat.cast_succ]
    ring
  natCast := fun m => ⟨fun k => if k ∈ M.I₀ then (m : ℂ) else 0⟩
  natCast_zero := by apply mfGrRingOfC_ext; funext k; simp
  natCast_succ m := by
    apply mfGrRingOfC_ext; funext k
    show (if k ∈ M.I₀ then (↑(m + 1) : ℂ) else 0) =
      (if k ∈ M.I₀ then (m : ℂ) else 0) + (if k ∈ M.I₀ then 1 else 0)
    split <;> simp
  intCast := fun m => ⟨fun k => if k ∈ M.I₀ then (m : ℂ) else 0⟩
  intCast_ofNat m := by
    apply mfGrRingOfC_ext; funext k
    show (if k ∈ M.I₀ then (Int.ofNat m : ℂ) else 0) =
         (if k ∈ M.I₀ then (m : ℂ) else 0)
    simp [Int.cast_natCast]
  intCast_negSucc m := by
    apply mfGrRingOfC_ext; funext k
    show (if k ∈ M.I₀ then (Int.negSucc m : ℂ) else 0) =
         -(if k ∈ M.I₀ then ((m + 1 : ℕ) : ℂ) else 0)
    split
    · simp [Int.negSucc_eq]
    · simp


end MfGrRingOfC
end
end MultifusionRingDef
