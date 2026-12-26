module
public import Mathlib.LinearAlgebra.Dual.Lemmas
@[expose] public section


namespace ReflexiveSheaf

section

variable (R : Type*) [CommRing R]

open Module in
/-- An invertible sheaf (here represented as the rank-one free module) is reflexive. -/
instance invertibleSheaf_isReflexive : IsReflexive R (Fin 1 → R) :=
  Module.instIsReflexiveOfFiniteOfProjective R _

end

end ReflexiveSheaf
