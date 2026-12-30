import Theorem.Data.Set.Sets
import Lemma.Int.LtNegS.Gt
open Int


@[path]
private lemma main
  [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
  {x a b : α}
-- given
  (h : x ∈ Ioo a b) :
-- imply
  -x ∈ Ioo (-b) (-a) :=
-- proof
  ⟨LtNegS.Gt h.right, LtNegS.Gt h.left⟩


-- created on 2025-10-01
