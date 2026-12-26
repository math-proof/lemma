module
public import Def.MathlibExtTest.AlgebraicGeometry.EllipticCurve.VariableChangePoint
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Def.MathlibExtTest.AlgebraicGeometry.EllipticCurve.PointCount
public import Instance.IsShortNF
@[expose] public section


namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.VariableChangePoint

instance : curve.IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, isUnit_iff_ne_zero]
  decide

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.VariableChangePoint

namespace WeierstrassCurve.Affine.PointCountTest.ZModFive

open WeierstrassCurve

instance : curve.IsElliptic :=
  WeierstrassCurve.IsElliptic.mk (by
    rw [curve.Δ_of_isShortNF]
    apply isUnit_iff_ne_zero.mpr
    have h : (16 : ZMod 5) ≠ 0 ∧ (27 : ZMod 5) ≠ 0 := ⟨by decide, by decide⟩
    simpa [curve] using h)

end WeierstrassCurve.Affine.PointCountTest.ZModFive

