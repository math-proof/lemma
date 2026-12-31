module
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part7
public import Abbrev.Series.Series.Int
public import Theorem.Analysis.Section_7_3
public import Abbrev.Analysis.Section_7_4
public import Theorem.Analysis.Section_8_1.Part4
public import Theorem.Analysis.Section_8_2
@[expose] public section


namespace Chapter8

open Chapter7 Chapter7.Series Finset Function Filter in
open Classical in
/-- The definition has been chosen to give a sensible value when {name}`X` is finite, even though
{name}`AbsConvergent` is by definition false in this context. -/
noncomputable abbrev Sum {X:Type} (f: X → ℝ) : ℝ := if h: AbsConvergent f then (f ∘ h.choose:Series).sum else
  if _hX: Finite X then (∑ x ∈ @univ X (Fintype.ofFinite X), f x) else 0

end Chapter8


namespace Chapter8

/-- A generalized sum.  Note that this will give junk values if {name}`f` is not {name}`AbsConvergent'`. -/
noncomputable abbrev Sum' {X:Type} (f: X → ℝ) : ℝ := Sum (fun x : { x | f x ≠ 0 } ↦ f x)

end Chapter8
