module
public import Def.v1.Atlas.NumberTheoryI.code.Ideles
@[expose] public section


namespace Ideles

noncomputable abbrev IdeleClassGroup (K : Type*) [Field K] [NumberField K] := (IdeleGroup K) ⧸ (principalIdeles K)

end Ideles
