module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.DegreePullback
public import Def.v1.Atlas.ArithmeticGeometry.code.RationalLineCriterion
public import Def.v1.Atlas.ArithmeticGeometry.code.Divisors.Part8
public import Abbrev.Type.Type.Type
@[expose] public section


attribute [instance] ClosedPointRes.residueFieldField ClosedPointRes.residueFieldAlgebra
    ClosedPointRes.finiteDimensional

namespace ClosedPoint.CurveWithOrd

variable {G : Type*} {C : Type*} [Group G] [MulAction G C]
section
variable {C : Type*} {F : Type*} [Field F] [FunctionFieldCurve C F]
class CurveWithConstants (C : Type*) (k : Type*) (F : Type*) [Field k] [Field F]
    [Algebra k F] extends FunctionFieldCurve C F where
  const_isCoordRingElem : ∀ (a : kˣ),
    toFunctionFieldCurve.isCoordRingElem (Units.map (algebraMap k F).toMonoidHom a)
  const_inv_isCoordRingElem : ∀ (a : kˣ),
    toFunctionFieldCurve.isCoordRingElem (Units.map (algebraMap k F).toMonoidHom a)⁻¹
  algClosed_in_extension : ∀ (x : F), IsAlgebraic k x → x ∈ (algebraMap k F).range
  ord_zero_algebraic : ∀ (f : Fˣ), (∀ P : C, CurveWithOrd.ord P f = 0) →
    IsAlgebraic k (f : F)
  residue_eval : ∀ (P : C), ∃ (evalP : F →ₗ[k] k),
    ∀ (f : Fˣ), CurveWithOrd.ord P f ≥ 0 → evalP (f : F) = 0 →
      CurveWithOrd.ord P f ≥ 1
end

end ClosedPoint.CurveWithOrd
