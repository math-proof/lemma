module
public import Abbrev.FieldTheory.PuiseuxTheorem
@[expose] public section


namespace MetaMathlibExt.puiseux

noncomputable abbrev O (K : Type*) [Field K] := puiseuxValuationRing K

end MetaMathlibExt.puiseux
