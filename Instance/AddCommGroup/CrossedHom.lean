module
public import Theorem.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part2
@[expose] public section


namespace GaloisCohomology.CrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Crossed homomorphisms form an additive commutative group under pointwise operations. -/
instance : AddCommGroup (CrossedHom G A) where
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

end GaloisCohomology.CrossedHom
