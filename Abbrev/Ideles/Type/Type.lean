module
public import Def.v1.Atlas.NumberTheoryI.code.Ideles.Part2
@[expose] public section


namespace Ideles

noncomputable abbrev NormOneIdeleClassGroup (K : Type*) [Field K] [NumberField K] :=
    (OneIdeleGroup K) ⧸ (principalIdeles K).subgroupOf (OneIdeleGroup K)

end Ideles
