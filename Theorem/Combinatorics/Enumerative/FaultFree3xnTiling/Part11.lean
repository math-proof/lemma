module
import all Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part15
import all Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part7
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part15
public import Abbrev.MetaMathlibExt.Type.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/FaultFree3xnTiling.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
namespace MetaMathlibExt

theorem ff3_edgeProfileRows_nonempty {n : ℕ} (E : ff3FaultFreeEdgeMatchings n)
    (k : Fin n) : (ff3EdgeProfileRows E k).Nonempty := by
  obtain ⟨r, hr⟩ := E.property.2 k
  exact ⟨r, by simp [ff3EdgeProfileRows, hr]⟩

end MetaMathlibExt
