module
public import Structure.LGV.PathTuple.FunctionFin_Path.All_EqStartPaths.All_EqFinishPaths
@[expose] public section


namespace LGV

/-- The set of path tuples from 𝐀 to σ(𝐁) paired with the permutation σ -/
abbrev pathTupleWithPerm.{u_3} {V : Type u_3} [DecidableEq V] {D : SimpleDigraph V} {k : ℕ}
    (A B : kVertex V k) : Type _ :=
  (σ : Equiv.Perm (Fin k)) × PathTuple D k A (permuteKVertex σ B)

end LGV
