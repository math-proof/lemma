import Lemma.Set.Or_NotIn.All
import Lemma.Set.Any_In.is.Ne_Empty
open Set Bool


@[path]
private lemma main
  {A B : Set α}
-- given
  (h : ∀ x ∈ A, x ∉ B) :
-- imply
  A ∩ B = ∅ := by
-- proof
  have := Or_NotIn.All h
  contrapose this
  have := Any_In.of.Ne_Empty this
  aesop


-- created on 2018-03-05
-- updated on 2026-12-15
