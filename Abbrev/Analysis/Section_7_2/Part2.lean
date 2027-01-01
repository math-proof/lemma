module

public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Theorem.Analysis.Section_7_2.Part2
@[expose] public section

/-!
# Analysis I, Section 7.2: Infinite series

I have attempted to make the translation as faithful a paraphrasing as possible of the original
text. When there is a choice between a more idiomatic Lean solution and a more faithful
translation, I have generally chosen the latter. In particular, there will be places where the
Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided
doing so.

Main constructions and results of this section:

- Formal series and their limits.
- Absolute convergence; basic series laws.

-/


namespace Chapter7

open BigOperators

/-- Definition 7.2.2 (Convergence of series) -/
noncomputable abbrev Series.«partial» (s : Series) (N:ℤ) : ℝ := ∑ n ∈ Finset.Icc s.m N, s.seq n

end Chapter7
