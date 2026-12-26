module
public import Mathlib
@[expose] public section


namespace ArithmeticGeometry.FunctionField_k

section

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]

instance instIsDiscreteValuationRingSubtypeValuationSubring {K : Type*} [Field K]
    (p : { V : ValuationSubring K // IsDiscreteValuationRing V }) :
    IsDiscreteValuationRing ↥p.val := p.prop

end

end ArithmeticGeometry.FunctionField_k
