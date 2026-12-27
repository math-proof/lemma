import Lemma.Int.In_Range.is.Mod.In_Range
open Int


@[path]
private lemma main
  {x a b d : ℤ}
-- given
  (h : x ∈ Range a b d) :
-- imply
  x ∈ Range a b (Int.sign d) ∧ x % d = a % d :=
-- proof
  and_comm.mp (Mod.In_Range.of.In_Range h)


-- created on 2023-05-30
-- updated on 2026-12-27
