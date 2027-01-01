module
public import Mathlib
public import Theorem.FC.Green25_upper_solution.Part7
public import Def.Green25.Nat.Nat
@[expose] public section
open Asymptotics Filter Finset


namespace Green25

noncomputable def fallbackPartition25 (N : ℕ) : Finpartition (Icc 1 N) :=
  let s : Setoid ℕ := ⊤
  letI : DecidableRel s.r := Classical.decRel _
  Finpartition.ofSetSetoid s _

noncomputable def selectedPartition25 (N : ℕ) : Finpartition (Icc 1 N) :=
  if h : 5 ≤ level25 N ∧ scale25 (level25 N) ≤ N then
    Classical.choose (tiled_digit_partition (level25 N) N h.1 (by simpa [scale25] using h.2))
  else fallbackPartition25 N

end Green25
