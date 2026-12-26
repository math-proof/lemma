module
public import Instance.Analysis.Section_3_1
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.inst_coe_set : Coe Set (_root_.Set Object) where
  coe X := { x | x ∈ X }

end

end Chapter3
