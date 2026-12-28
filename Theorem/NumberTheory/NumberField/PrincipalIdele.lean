module
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import Abbrev.NumberField.TypeMax.Type.Type
public import Theorem.Nat.NumberField.Idele


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/PrincipalIdele.lean -/
/-
Author: @toskua, Avocado
-/
/-!
# Discreteness of principal ideles

ATLAS NumberTheoryI N543 / Proposition 26.6, in the native restricted-product
model: the principal ideles embed discretely.
-/
namespace NumberField.TopologicalIdeleGroup

variable (K : Type*) [Field K] [NumberField K]
end NumberField.TopologicalIdeleGroup
noncomputable section

end
