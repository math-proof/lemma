module
public import Theorem.Analysis.Section_8_1.Part3
@[expose] public section


namespace Chapter8

open Classical in
noncomputable abbrev Nat.min (X : Set ℕ) : ℕ := if hX : X.Nonempty then (exists_unique_min hX).exists.choose else 0

end Chapter8
