module
public import Structure.v1.Atlas.LieGroups.code.DModulesII
@[expose] public section


namespace DModulesII

abbrev MonodromicDModule (k : Type*) [Field k]
    (T : Type*) [CommGroup T]
    (D' : Type*) [Ring D'] [Algebra k D']
    (M : Type*) [AddCommGroup M] [Module k M] [Module D' M] :=
  WeaklyEquivDModule k T D' M

end DModulesII
