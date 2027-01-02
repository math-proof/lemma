module
public import Def.MetaMathlibExt.SimeqTorsionPtsS.AbsoluteGaloisGroupRat.Nat.AffineRat
@[expose] public section


namespace MetaMathlibExt

open WeierstrassCurve in
/-- The mod-`p` Galois representation `ρ_{E,p}` as a monoid homomorphism. -/
noncomputable def galRep (W : Affine ℚ) (p : ℕ) :
    Field.absoluteGaloisGroup ℚ →* (torsionPts W p ≃ₗ[ZMod p] torsionPts W p) where
  toFun σ := galLinearEquiv W p σ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    change galLinearMap W p 1 x = _
    rw [galLinearMap_one_apply]
    rfl
  map_mul' := fun σ τ => by
    apply LinearEquiv.ext
    intro x
    change galLinearMap W p (σ * τ) x = _
    rw [galLinearMap_mul_apply]
    rfl

end MetaMathlibExt
