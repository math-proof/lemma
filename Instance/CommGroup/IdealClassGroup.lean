module
public import Abbrev.v1.Atlas.NumberTheoryI.code.FractionalIdeals.Part3
@[expose] public section


section

variable (A : Type*) [CommRing A] [IsDomain A]
  (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

noncomputable instance IdealClassGroup.commGroup : CommGroup (IdealClassGroup A) := inferInstance

end
