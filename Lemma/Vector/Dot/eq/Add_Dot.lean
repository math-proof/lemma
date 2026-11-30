import Lemma.Vector.Dot.eq.SumMul
open Vector


@[path]
private lemma main
  [Add α] [Zero α] [Mul α]
-- given
  (x y : List.Vector α (.succ n)) :
-- imply
  x ⬝ᵥ y = x.head * y.head + x.tail ⬝ᵥ y.tail := by
-- proof
  repeat rw [Dot.eq.SumMul]
  rw [Eq_Cons_Tail.head x, Eq_Cons_Tail.head y]
  rfl

/-- The function view of `Add_Dot`: the dot product splits into the heads and the tails. -/
@[path]
private lemma Fun
  [AddCommMonoid α] [Mul α]
-- given
  (x y : Fin (n + 1) → α) :
-- imply
  x ⬝ᵥ y = x.head * y.head + x.tail ⬝ᵥ y.tail := by
-- proof
  rw [show (x ⬝ᵥ y) = ∑ i, x[i] * y[i] from rfl]
  rw [show (x.tail ⬝ᵥ y.tail) = ∑ i, x.tail i * y.tail i from rfl]
  rw [Fin.sum_univ_succ]
  simp [Function.head, Function.tail, Fin.succ]


-- created on 2026-07-15
-- updated on 2026-11-30
