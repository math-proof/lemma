module
public import Theorem.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part4
@[expose] public section


namespace GaloisCohomology.ContCrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]

/-- Continuous crossed homomorphisms form an additive commutative group. -/
instance : AddCommGroup (ContCrossedHom G A) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc α β γ := by ext g; simp [add_assoc]
  zero_add α := by ext g; simp
  add_zero α := by ext g; simp
  add_comm α β := by ext g; simp [add_comm]
  neg_add_cancel α := by ext g; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

end

end GaloisCohomology.ContCrossedHom
