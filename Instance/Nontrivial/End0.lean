module
public import Abbrev.v1.Atlas.EllipticCurves.code.EndomorphismNorm
@[expose] public section


namespace PositiveDefiniteInvolutionAlgebra

section

variable {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve.Affine F)

/-- The endomorphism algebra `End⁰(E)` is nontrivial (contains both `0` and `1`). -/
noncomputable instance End0.instNontrivial :
    Nontrivial (End0 E) := by
  letI := _root_.WeierstrassCurve.Affine.EndomorphismAlgebra.instRing E
  -- upstream gap: nontriviality of `End(E) ⊗[ℤ] ℚ` needs injectivity of
  -- `ℤ → End(E)` and flatness of `ℚ` (upstream EndAlgClassification.lean:751)
  sorry

end

end PositiveDefiniteInvolutionAlgebra
