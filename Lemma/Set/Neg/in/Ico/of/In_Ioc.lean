import Theorem.Data.Set.Sets
import Lemma.Int.LeNegS.Ge
import Lemma.Int.LtNegS.Gt
open Int


@[path]
private lemma main
  [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
  {x a b : α}
-- given
  (h : x ∈ Ioc a b) :
-- imply
  -x ∈ Ico (-b) (-a) :=
-- proof
  ⟨LeNegS.Ge h.right, LtNegS.Gt h.left⟩


-- created on 2025-10-01
