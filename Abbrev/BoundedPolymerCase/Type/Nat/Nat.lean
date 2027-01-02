module
public import Mathlib
@[expose] public section


namespace StatMech.Exact3D.BoundedPolymerCase

abbrev StableKey (maxDegree maxRange : ℕ) : Type :=
  List (List ℤ) ×ₗ (Fin (maxDegree + 1) ×ₗ Fin (maxRange + 1))

end StatMech.Exact3D.BoundedPolymerCase
