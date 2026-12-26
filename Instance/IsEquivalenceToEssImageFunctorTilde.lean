module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
@[expose] public section


namespace QCohMathlib

section

variable {R : CommRingCat.{u}}

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- The corestriction of tilde to its essential image is an equivalence of
categories, since tilde is fully faithful. -/
instance tilde_toEssImage_isEquivalence :
    (tilde.functor R).toEssImage.IsEquivalence :=
  Functor.IsEquivalence.mk

end

end QCohMathlib
