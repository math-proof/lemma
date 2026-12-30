import Theorem.Data.Set.Sets
import Lemma.Int.LeNegS.of.Ge
import Lemma.Int.LtNegS.Gt
open Int


@[path]
private lemma main
  [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
  {x a b : α}
-- given
  (h : x ∈ Ico a b) :
-- imply
  -x ∈ Ioc (-b) (-a) :=
-- proof
  ⟨LtNegS.Gt h.right, LeNegS.of.Ge h.left⟩


-- created on 2025-10-01
