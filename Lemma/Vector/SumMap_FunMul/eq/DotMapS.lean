import Lemma.Vector.Cons_ValTail.eq.Val
import Lemma.Vector.Dot.eq.Add_Dot
import Lemma.Vector.Dot.eq.Zero
import Lemma.Vector.SumMapVal.eq.SumMap
open Vector


@[path]
private lemma main
  [Add β] [Zero β] [Mul β]
-- given
  (s : List.Vector α n)
  (f₁ f₂ : α → β) :
-- imply
  (s.map fun x => f₁ x * f₂ x).sum = (s.map f₁) ⬝ᵥ s.map f₂ := by
-- proof
  induction n with
  | zero =>
    simp [Dot.eq.Zero, Sum.eq.Zero]
  | succ n ih =>
    rw [← SumMapVal.eq.SumMap (f := fun x => f₁ x * f₂ x)]
    have hval : s.val = s.head :: s.tail.val := Val.eq.Cons_ValTail.head s
    rw [hval, List.map_cons, List.sum_cons]
    have h_dot₁ : s.map f₁ = f₁ s.head ::ᵥ s.tail.map f₁ := by
      rw [Eq_Cons_Tail s]
      apply List.Vector.map_cons
    have h_dot₂ : s.map f₂ = f₂ s.head ::ᵥ s.tail.map f₂ := by
      rw [Eq_Cons_Tail s]
      apply List.Vector.map_cons
    have : (s.map f₁) ⬝ᵥ s.map f₂ = f₁ s.head * f₂ s.head + (s.tail.map f₁) ⬝ᵥ s.tail.map f₂ := by
      rw [Dot.eq.Add_Dot]
      rw [h_dot₁, h_dot₂]
      rfl
    rw [this]
    apply congr_arg₂ (· + ·) rfl
    apply ih

@[path]
private lemma Fun
  [AddCommMonoid β] [Mul β]
-- given
  (s : Fin n → α)
  (f₁ f₂ : α → β) :
-- imply
  (s.map fun x => f₁ x * f₂ x).sum = (s.map f₁) ⬝ᵥ s.map f₂ := by
-- proof
  rw [show ((s.map f₁) ⬝ᵥ s.map f₂) = ∑ i, (s.map f₁)[i] * (s.map f₂)[i] from rfl]
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp [Function.map]


-- created on 2024-07-01
-- updated on 2026-11-30
