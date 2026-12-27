module
public import Def.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv
@[expose] public section


namespace ArithmeticGeometry.Thm19_2

section

variable (k : Type u) [Field k] [PerfectField k]

noncomputable instance SmProjCurve.algebraFunctionField (C : SmProjCurve k) :
    Algebra k C.toScheme.functionField :=
  (C.algebraMapHom k).hom.toAlgebra

end

end ArithmeticGeometry.Thm19_2
