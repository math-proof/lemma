module
public import Structure.Combinatorics.Enumerative.Partition.NPartition
@[expose] public section


namespace AlgebraicCombinatorics.SymmetricFunctions

/-- Alias for the canonical `NPartition` type within this namespace.
    An N-partition is a weakly decreasing N-tuple of nonnegative integers.
    (Definition def.sf.Npar)

    This is represented as a function `Fin N → ℕ` that is antitone
    (i.e., `i ≤ j → parts j ≤ parts i`).

    All basic operations (`size`, `length`, `zero`, etc.) and lemmas are inherited
    from the canonical `_root_.NPartition` definition in `NPartition.lean`. -/
abbrev NPartition (N : ℕ) := _root_.NPartition N

end AlgebraicCombinatorics.SymmetricFunctions
