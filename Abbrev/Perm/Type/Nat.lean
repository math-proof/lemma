module
public import Mathlib
@[expose] public section


namespace Equiv.Perm

/-- A word is a list of indices representing simple transpositions. -/
abbrev Word (n : ℕ) := List (Fin (n - 1))

end Equiv.Perm
