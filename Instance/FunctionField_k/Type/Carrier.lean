module
public import Instance.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv
@[expose] public section


namespace ArithmeticGeometry.Thm19_2

section

variable (k : Type u) [Field k] [PerfectField k]

instance FunctionFieldCat.toFunctionField_k (F : FunctionFieldCat k) :
    ArithmeticGeometry.FunctionField_k k F.carrier where
  finitelyGenerated := F.finitelyGenerated
  transcendenceDegreeOne := F.transcendenceDegreeOne
  algClosedInF := fun x hx => by
    have := F.algClosedInF x hx
    rwa [IntermediateField.mem_bot, Set.mem_range]

end

end ArithmeticGeometry.Thm19_2
