module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.PicardProjective.Part5
@[expose] public section


namespace PicardProjective

open MvPolynomial in
/-- The graded Picard group is an additive commutative group. -/
noncomputable instance gradedPicardGroupAddCommGroup (σ : Type*) (k : Type*) [Field k] :
    AddCommGroup (GradedPicardGroup σ k) where
  add_assoc a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    apply Quotient.sound
    apply ring_assoc_equiv <;> simp [HomogFraction.mul, mul_assoc, Nat.add_assoc]
  zero_add a := by
    induction a using Quotient.ind
    apply Quotient.sound
    apply ring_assoc_equiv <;> simp [HomogFraction.mul, HomogFraction.one]
  add_zero a := by
    induction a using Quotient.ind
    apply Quotient.sound
    apply ring_assoc_equiv <;> simp [HomogFraction.mul, HomogFraction.one]
  neg_add_cancel a := by
    induction a using Quotient.ind
    rename_i p
    apply Quotient.sound
    refine ⟨1, 1, 0, 0, one_ne_zero, one_ne_zero,
      isHomogeneous_one σ k, isHomogeneous_one σ k, rfl, ?_⟩
    simp only [HomogFraction.mul, HomogFraction.inv, HomogFraction.one]
    have h : p.den * p.num * 1 * 1 = 1 * 1 * (p.num * p.den) := by ring
    rw [h]
  add_comm a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    apply Quotient.sound
    apply ring_assoc_equiv <;> simp [HomogFraction.mul, mul_comm, Nat.add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

end PicardProjective
