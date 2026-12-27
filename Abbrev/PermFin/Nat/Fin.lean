module
public import Def.GroupTheory.Perm.Inversions1
@[expose] public section


namespace Equiv.Perm

/-- Alias for the canonical Lehmer entry definition from `AlgebraicCombinatorics.Perm.lehmerEntry`.
    Counts inversions (i, j) with first coordinate i. -/
abbrev lehmerEntry {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  AlgebraicCombinatorics.Perm.lehmerEntry σ i

end Equiv.Perm
