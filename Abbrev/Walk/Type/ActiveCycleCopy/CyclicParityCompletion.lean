module
public import Def.Combinatorics.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.VertexConnectivity
public import Theorem.SimpleGraph.Contraction
public import Theorem.SimpleGraph.EdgeIndexedMultigraph
public import Theorem.SimpleGraph.Riha
public import Theorem.Combinatorics.SimpleGraph.VertexConnectivity
public import Theorem.Combinatorics.SimpleGraph.Contraction.Part3
public import Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part4
public import Def.Combinatorics.SimpleGraph.Riha
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.ZMod.Basic
public import Abbrev.Walk.Type.ActiveCycleCopy.CyclicParityCompletion.Function_ComponentTrailCover
@[expose] public section


namespace SimpleGraph.Walk

/-- Active copied-edge indices other than the deleted index. -/
abbrev UncutActiveCycleCopy {n : ℕ} [NeZero n] {d : Fin n → ℕ}
    (q : CyclicParityCompletion d) (cut : ActiveCycleCopy q) :=
  {i : ActiveCycleCopy q // i.1 ≠ cut.1}

end SimpleGraph.Walk
