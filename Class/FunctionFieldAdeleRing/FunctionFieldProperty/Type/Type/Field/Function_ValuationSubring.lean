module
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Def.v1.Atlas.ArithmeticGeometry.code.EffectiveDivisors
public import Def.v1.Atlas.ArithmeticGeometry.code.CanonicalDivisors.Part2
public import Theorem.v1.Atlas.ArithmeticGeometry.code.RiemannRoch.Part2
public import Abbrev.Type.Type.Type
@[expose] public section
open scoped RestrictedProduct


namespace FunctionFieldAdeleRing

/-- Assumed: from a family $(O_p)_{p \in P}$ of valuation subrings of $F$ one obtains the
function-field-curve structure on $P$ used elsewhere. -/
class FunctionFieldProperty (F : Type*) (P : Type*) [Field F]
    (O : P → ValuationSubring F) extends ClosedPoint.FunctionFieldCurve P F

end FunctionFieldAdeleRing
