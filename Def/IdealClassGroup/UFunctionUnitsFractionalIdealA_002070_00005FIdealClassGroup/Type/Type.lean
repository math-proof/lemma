module
public import Abbrev.Type.Type
@[expose] public section
open nonZeroDivisors


noncomputable def IdealClassGroup.mk (A : Type*) [CommRing A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] :
    (FractionalIdeal A⁰ K)ˣ →* IdealClassGroup A :=
  ClassGroup.mk K
