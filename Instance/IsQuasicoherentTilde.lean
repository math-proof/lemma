module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
@[expose] public section


namespace QCohMathlib

section

variable {R : CommRingCat.{u}}

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- For every module `M`, the sheaf `M̃` is quasi-coherent (Cor 16). -/
instance tilde_isQuasicoherent (M : ModuleCat.{u} R) :
    (tilde M).IsQuasicoherent := inferInstance

end

end QCohMathlib
