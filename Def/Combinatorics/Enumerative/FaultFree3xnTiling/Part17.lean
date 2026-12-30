module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Theorem.Combinatorics.Enumerative.FaultFree3xnTiling.Part12
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/FaultFree3xnTiling.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt

noncomputable def ff3EdgeVertical {n : ℕ} (E : ff3FaultFreeEdgeMatchings n)
    (j : Fin (n + 1)) : Option (Fin 2) :=
  if Sum.inr ((0 : Fin 2), j) ∈ E.1 then some 0
  else if Sum.inr ((1 : Fin 2), j) ∈ E.1 then some 1 else none

end MetaMathlibExt
