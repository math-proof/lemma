import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Finset.SumRange.eq.Sum)
- [comm](?lemma=Finset.Sum.eq.SumRange)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (n : ℕ)
  (f : ℕ → α) :
-- imply
  ∑ k < n, f k = ∑ k : Fin n, f k := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  apply Finset.sum_range


-- created on 2019-11-02
