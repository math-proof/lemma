import Lemma.Vector.Dot.eq.Add_Dot
import Notation.Data.Vector.Cons
open Vector


@[path]
private lemma main
  [Add α] [Zero α] [Mul α]
-- given
  (a a' : α)
  (s s' : List.Vector α n) :
-- imply
  (a ::ᵥ s) ⬝ᵥ (a' ::ᵥ s') = a * a' + s ⬝ᵥ s' := by
-- proof
  rw [Dot.eq.Add_Dot]
  rfl

@[path]
private lemma Fun
  [AddCommMonoid α] [Mul α]
-- given
  (a a' : α)
  (s s' : Fin n → α) :
-- imply
  (a ::ᵥ s) ⬝ᵥ (a' ::ᵥ s') = a * a' + s ⬝ᵥ s' := by
-- proof
  rw [show ((a ::ᵥ s) ⬝ᵥ (a' ::ᵥ s')) = ∑ i, (a ::ᵥ s) i * (a' ::ᵥ s') i from rfl]
  rw [show (s ⬝ᵥ s') = ∑ i, s[i] * s'[i] from rfl]
  rw [Fin.sum_univ_succ]
  simp [Function.cons]


-- created on 2024-07-01
-- updated on 2026-11-30
