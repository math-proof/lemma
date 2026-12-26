module
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part6
@[expose] public section


namespace ArithmeticGeometry.FunctionField_k

section

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
variable {F : Type*} [Field F] [Algebra k F]

instance AbstractCurve.zariskiTopology : TopologicalSpace (DVROfFunctionField k F) :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : F), U = (AbstractCurve.zeroLocus ({f} : Set F))ᶜ}

end

end ArithmeticGeometry.FunctionField_k
