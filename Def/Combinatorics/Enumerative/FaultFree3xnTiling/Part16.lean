module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Theorem.Combinatorics.Enumerative.FaultFree3xnTiling.Part11
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/FaultFree3xnTiling.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt

noncomputable def ff3EdgeProfile {n : ℕ} (E : ff3FaultFreeEdgeMatchings n)
    (k : Fin n) : ff3Profile :=
  ff3ProfileEquiv.symm ⟨ff3EdgeProfileRows E k, ff3_edgeProfileRows_nonempty E k⟩

end MetaMathlibExt
