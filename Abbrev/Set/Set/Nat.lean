module
public import Instance.Coe.Nat.Nat
@[expose] public section


namespace Chapter3

/--
  Here we set up some an analogue of Mathlib {lean}`Fin n` types within the Chapter 3 Set Theory,
  with rudimentary API.
-/
abbrev SetTheory.Set.Fin [SetTheory] (n:ℕ) : Set := nat.specify (fun m ↦ (m:ℕ) < n)

end Chapter3
