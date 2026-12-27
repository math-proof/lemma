module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section


namespace MathlibExt.NumberTheory.HilbertWaringWanted

abbrev hwOffDiag (N : ℕ) :=
  {p : Fin (N + 1) × Fin (N + 1) // p.1 ≠ p.2}

end MathlibExt.NumberTheory.HilbertWaringWanted
