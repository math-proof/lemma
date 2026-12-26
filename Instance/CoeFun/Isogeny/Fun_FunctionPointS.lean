module
public import Structure.v1.Atlas.EllipticCurves.code.Isogenies.Part6
@[expose] public section


namespace Isogeny

section

variable {F : Type u} [Field F] [DecidableEq F]
variable {E₁ E₂ E₃ : WeierstrassCurve.Affine F}

/-- An isogeny may be applied to points like a function. -/
instance : CoeFun (Isogeny E₁ E₂) (fun _ => E₁.Point → E₂.Point) where
  coe φ := φ.toAddMonoidHom

end

end Isogeny
