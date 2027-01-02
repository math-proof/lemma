module
public import Abbrev.Analysis.Section_5_1
@[expose] public section


namespace Chapter5

/--
Not in textbook: the sequence 3, 3 ... is 1-steady.
Intended as a demonstration of {name}`Rat.Steady.coe`.
-/
abbrev Sequence.from (a:Sequence) (n₁:ℤ) : Sequence :=
  mk' (max a.n₀ n₁) (fun n ↦ a.seq (n:ℤ))

end Chapter5
