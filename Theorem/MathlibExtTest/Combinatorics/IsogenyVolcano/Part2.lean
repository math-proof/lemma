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
public import Theorem.MathlibExtTest.Combinatorics.IsogenyVolcano
public import Def.IsogenyVolcano2
set_option autoImplicit false
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Combinatorics/IsogenyVolcano.lean -/

example : depthOneVolcano.isSurface false := rfl

example : depthOneVolcano.isFloor true := rfl

example : depthOneVolcano.IsDescendingEdge false true := by
  refine ⟨?_, rfl⟩
  decide

example : depthOneVolcano.IsAscendingEdge true false := by
  refine ⟨?_, rfl⟩
  decide

example :
  depthOneVolcano.IsDescendingEdge false true ↔
    depthOneVolcano.IsAscendingEdge true false :=
  Finset.IsogenyVolcano.descending_iff_ascending_symm
    (C := depthOneVolcano) (v := false) (w := true)

example :
  depthOneVolcano.IsHorizontalEdge false true ∨
    depthOneVolcano.IsDescendingEdge false true ∨
      depthOneVolcano.IsAscendingEdge false true := by
  apply Finset.IsogenyVolcano.edge_direction (C := depthOneVolcano)
    (v := false) (w := true)
  decide

