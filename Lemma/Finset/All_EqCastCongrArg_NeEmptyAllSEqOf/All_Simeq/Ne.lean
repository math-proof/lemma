import Lemma.Bool.EqCast.of.SEq
import Lemma.Finset.Eq.of.All_SEq.Ne_Empty
open Bool Finset


@[path]
private lemma main
  {V : α → Sort v}
  {s : Finset ι}
  {x : ι → V n}
  {y : ι → V n'}
-- given
  (h_s : s ≠ ∅)
  (h : ∀ i ∈ s, x i ≃ y i) :
-- imply
  ∀ i ∈ s, cast (congrArg V (Eq.of.All_SEq.Ne_Empty h_s h)) (x i) = y i := by
-- proof
  intro i hi
  apply EqCast.of.SEq
  exact h i hi


-- created on 2025-11-06
