import Initialize.Tactic.Attr.Basic
import Theorem.Combinatorics.Enumerative.LuckyParkingFunctions.Part12


/--
For a uniformly chosen weakly increasing parking function of length \(n\),
the expected number of cars that park in their preferred spot is \(3n/(n+2)\).
-/
@[path]
private lemma expected_lucky_spots_weakly_increasing_parking_functions_eq
  {n : ℕ}
-- given
  (hn : n > 0) :
-- imply
  let parkingFunctions := Finset.univ.filter fun a : Fin n → Fin n =>
    Monotone a ∧ ∀ i, (a i).val ≤ i.val
  (∑ a ∈ parkingFunctions, ((Finset.univ.filter fun i : Fin n => a i = i).card : ℚ)) / parkingFunctions.card = (3 : ℚ) * n / (n + 2) := by
-- proof
  apply MetaMathlibExt.expected_lucky_spots_weakly_increasing_parking_functions n hn


-- created on 2026-10-20
-- updated on 2026-12-30
