module
public import Def.v1.Atlas.ArithmeticGeometry.code.QuadraticForms
@[expose] public section


namespace QuadraticFormEquiv

section

variable {k : Type*} [Field k] [NeZero (2 : k)]
variable {V : Type*} [AddCommGroup V] [Module k V]

instance squaresSubgroupNormal : (squaresSubgroup k).Normal := Subgroup.normal_of_comm _

end

end QuadraticFormEquiv
