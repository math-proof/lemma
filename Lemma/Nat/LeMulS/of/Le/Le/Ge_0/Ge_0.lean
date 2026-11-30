import Lemma.Nat.LeMulS.of.Ge_0.Le
import Lemma.Nat.LeMulS.of.Le.Ge_0
import Theorem.Nat.Le.of.Le.Le
open Nat


@[path, comm 12]
private lemma main
  [Mul α] [Zero α] [Preorder α]
  [MulPosMono α] [PosMulMono α]
  {x a b : α}
-- given
  (h_b : b ≥ 0)
  (h_x : x ≥ 0)
  (h₁ : a ≤ b)
  (h₂ : x ≤ y) :
-- imply
  a * x ≤ b * y := by
-- proof
  have := LeMulS.of.Le.Ge_0 h₁ h_x
  apply Le.of.Le.Le this
  apply LeMulS.of.Ge_0.Le h_b h₂


-- created on 2018-07-02
