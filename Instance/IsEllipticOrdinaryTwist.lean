module
public import Theorem.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo.Part6
@[expose] public section


namespace MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo

section

variable {F : Type u} [Field F]

instance [CharP F 2] (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] : (ordinaryTwist W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, ordinaryTwist_discriminant,
    isUnit_iff_ne_zero]
  apply mul_ne_zero
  · have hb : W.a₆ ≠ 0 := by
      have h := W.Δ'.ne_zero
      rw [W.coe_Δ', WeierstrassCurve.Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
      exact h
    intro hC
    apply hb
    apply RatFunc.C_injective
    simpa using hC
  · exact pow_ne_zero 12 RatFunc.X_ne_zero

end

end MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwistCharTwo
