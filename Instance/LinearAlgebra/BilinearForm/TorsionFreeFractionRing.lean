module

public import Mathlib.RingTheory.Localization.FractionRing

public instance (priority := 1000) Module.instIsTorsionFreeFractionRing
    (A K : Type*) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] [IsDomain A] :
    Module.IsTorsionFree A K :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective A K)
