module
public import Theorem.AlgebraicGeometry.EllipticCurve.ManinTwist.Part4
@[expose] public section


namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist

section

variable {F : Type u} [Field F]

instance (W : WeierstrassCurve F) [W.IsCharNeTwoNF] [W.IsElliptic] :
    (twist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, twist_discriminant, isUnit_iff_ne_zero]
  apply mul_ne_zero (pow_ne_zero 6 (cubicRat_ne_zero W))
  have hΔ : W.Δ ≠ 0 := by
    rw [← W.coe_Δ']
    exact Units.ne_zero W.Δ'
  simpa using RatFunc.C_injective.ne hΔ

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist
