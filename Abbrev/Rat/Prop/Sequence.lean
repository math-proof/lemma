module
public import Mathlib
public import Def.Analysis.Section_4_3
public import Abbrev.Sequence.Sequence.squares
public import Abbrev.Sequence.Sequence.three
public import Abbrev.Sequence.Sequence.squares_from_three
public import Abbrev.Sequence.Sequence.Int.from
@[expose] public section


/--
A slight generalization of Definition 5.1.3 - definition of {name}`ε`-steadiness for a sequence with an
arbitrary starting point {lean}`a.n₀`
-/
abbrev Rat.Steady (ε: ℚ) (a: Chapter5.Sequence) : Prop :=
  ∀ n ≥ a.n₀, ∀ m ≥ a.n₀, ε.Close (a.seq n) (a.seq m)


/-- Definition 5.1.6 (Eventually ε-steady) -/
abbrev Rat.EventuallySteady (ε: ℚ) (a: Chapter5.Sequence) : Prop := ∃ N ≥ a.n₀, ε.Steady (a.from N)
