import Lemma.Int.LeMul.Ge_0.Le_0
import Lemma.Int.LeMul.Le_0.Ge_0
open Int


@[path]
private lemma main
  [MulZeroClass α]
  [PartialOrder α]
  [PosMulStrictMono α] [MulPosStrictMono α]
  {x y : α}
-- given
  (h : x ≤ 0 ∧ y ≥ 0 ∨ y ≤ 0 ∧ x ≥ 0) :
-- imply
  0 ≥ x * y := by
-- proof
  cases h with
  | inl h =>
    apply LeMul.Ge_0.Le_0 h.left h.right
  | inr h =>
    apply LeMul.Le_0.Ge_0 h.right h.left


-- created on 2025-03-29
-- updated on 2027-01-01
