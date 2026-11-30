import Lemma.Vector.Dot.eq.SumMul
import Lemma.Vector.Sum.eq.Zero
open Vector


@[path]
private lemma main
  [Add α] [Zero α] [Mul α]
-- given
  (x y : List.Vector α 0) :
-- imply
  x ⬝ᵥ y = 0 := by
-- proof
  rw [Dot.eq.SumMul]
  apply Sum.eq.Zero

/-- The function view of `Zero`: the dot product of two empty functions is zero. -/
@[path]
private lemma Fun
  [AddCommMonoid α] [Mul α]
-- given
  (x y : Fin 0 → α) :
-- imply
  x ⬝ᵥ y = 0 := by
-- proof
  rw [show (x ⬝ᵥ y) = ∑ i, x[i] * y[i] from rfl]
  simp


-- created on 2024-07-01
-- updated on 2026-11-30
