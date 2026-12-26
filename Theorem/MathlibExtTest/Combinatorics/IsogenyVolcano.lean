module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Def.Combinatorics.IsogenyVolcano.Part2
public import Instance.DecidablePred.IsSurface
public import Theorem.Finset.IsogenyVolcano
public import Mathlib.Tactic.FinCases
public import Def.MathlibExtTest.Combinatorics.IsogenyVolcano
set_option autoImplicit false


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/IsogenyVolcano.lean -/

example : singletonLoopVolcano.isSurface () := rfl

example : singletonLoopVolcano.isFloor () := rfl

example : singletonLoopVolcano.graph.degree () = 2 := by
  change Finset.sum Finset.univ (fun _ : Unit => 2) = 2
  simp

example : singletonLoopVolcano.IsHorizontalEdge () () := by
  refine ⟨?_, rfl, rfl⟩
  decide

example :
    singletonLoopVolcano.IsHorizontalEdge () () ∨
      singletonLoopVolcano.IsDescendingEdge () () ∨
        singletonLoopVolcano.IsAscendingEdge () () := by
  apply IsogenyVolcano.edge_direction (C := singletonLoopVolcano) () ()
  decide

