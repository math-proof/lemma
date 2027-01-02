module
public import Def.MetaMathlibExt.FunctionAbsoluteGaloisGroupRatSimeqTorsionPtsS.Nat.AffineRat
@[expose] public section


namespace MetaMathlibExt

open WeierstrassCurve in
/-- The determinant of the mod-`p` representation. -/
noncomputable def galDetHom (W : Affine ℚ) (p : ℕ) :
    Field.absoluteGaloisGroup ℚ →* (ZMod p)ˣ :=
  LinearEquiv.det.comp (galRep W p)

end MetaMathlibExt
