import Lemma.Vector.Dot.eq.SumMul
open Nat Vector


/--
attribute generated:
- [path](?lemma=Vector.Dot)
- [comm](?lemma=Vector.Dot.comm)
-/
@[path, comm]
private lemma main
  [CommMagma α] [AddCommMonoid α]
-- given
  (a b : List.Vector α n) :
-- imply
  a ⬝ᵥ b = b ⬝ᵥ a := by
-- proof
  rw [Dot.eq.SumMul, Dot.eq.SumMul, _root_.mul_comm]

/-- The function view of `Comm`: the dot product is commutative. -/
@[path, comm]
private lemma Fun
  [CommMagma α] [AddCommMonoid α]
-- given
  (a b : Fin n → α) :
-- imply
  a ⬝ᵥ b = b ⬝ᵥ a := by
-- proof
  rw [show (a ⬝ᵥ b) = ∑ i, a[i] * b[i] from rfl]
  rw [show (b ⬝ᵥ a) = ∑ i, b[i] * a[i] from rfl]
  exact Finset.sum_congr rfl (fun i _ => _root_.mul_comm _ _)


-- created on 2026-07-29
-- updated on 2026-12-07
