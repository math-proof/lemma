module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Abbrev.NumberField.TypeMax.Type.Type
public import Theorem.Nat.NumberField.Idele
public import Theorem.MathlibExtTest.NumberTheory.NumberField.Idele


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/NumberField/Idele.lean -/
/-
Author: @toskua, Avocado
-/
noncomputable section

open NumberField IsDedekindDomain

section TestIntRational

@[expose]
def testAdeleUnitsToIdele : (AdeleRing ℤ ℚ)ˣ →* TopologicalIdeleGroup ℤ ℚ :=
  (TopologicalIdeleGroup.unitsEquiv ℤ ℚ).toMonoidHom

@[expose]
def testIdeleToAdeleUnits : TopologicalIdeleGroup ℤ ℚ →* (AdeleRing ℤ ℚ)ˣ :=
  (TopologicalIdeleGroup.unitsEquiv ℤ ℚ).symm.toMonoidHom

end TestIntRational
end
