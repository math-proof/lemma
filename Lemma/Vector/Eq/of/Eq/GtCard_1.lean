import Lemma.Vector.Card.eq.PowCard
import Lemma.Nat.Eq.of.Pow.Gt_1
open Vector Nat


@[path]
private lemma main
  [Fintype ι]
-- given
  (h₀ : Fintype.card ι > 1)
  (h₁ : List.Vector ι n = List.Vector ι m) :
-- imply
  n = m := by
-- proof
  have h_n := Card.eq.PowCard (ι := ι) n
  have h_m := Card.eq.PowCard (ι := ι) m
  have h_card : Fintype.card (List.Vector ι n) = Fintype.card (List.Vector ι m) := by simp_all
  have h_eq := h_n.symm.trans h_card |>.trans h_m
  apply Eq.of.Pow.Gt_1 h₀ h_eq

@[path]
private lemma Fun
  [Fintype ι]
-- given
  (h₀ : Fintype.card ι > 1)
  (h₁ : (Fin n → ι) = (Fin m → ι)) :
-- imply
  n = m := by
-- proof
  have h_card : Fintype.card (Fin n → ι) = Fintype.card (Fin m → ι) := by
    simp only [h₁]
  simp only [Fintype.card_fun, Fintype.card_fin] at h_card
  apply Eq.of.Pow.Gt_1 h₀ h_card


-- created on 2025-05-23
-- updated on 2026-11-29
