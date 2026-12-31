import Theorem.Data.Set.Sets
import Lemma.Int.LeNegS.Ge
open Int


@[path]
private lemma main
  [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
  {x a b : α}
-- given
  (h : x ∈ Icc a b) :
-- imply
  -x ∈ Icc (-b) (-a) :=
-- proof
  ⟨LeNegS.Ge h.right, LeNegS.Ge h.left⟩


-- created on 2018-05-14
-- updated on 2026-10-26
