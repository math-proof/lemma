module
public import Abbrev.Type.Type
@[expose] public section


section

variable (A : Type*) [CommRing A] [IsDomain A]
  (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]

noncomputable instance IdealClassGroup.commGroup : CommGroup (IdealClassGroup A) := inferInstance

end
