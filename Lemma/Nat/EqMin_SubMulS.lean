module
public import Lemma.Nat.Le_SubMulS
open Nat


@[path]
private lemma left
  {n : ℕ}
-- given
  (m : ℕ)
  (i : Fin n) :
-- imply
  m ⊓ (m * n - m * i) = m := by
-- proof
  have := Le_SubMulS.left (n := n) (m := m) (i := i)
  simp [this]

@[path]
private lemma main
  {n : ℕ}
-- given
  (m : ℕ)
  (i : Fin n) :
-- imply
  m ⊓ (n * m - i * m) = m := by
-- proof
  have := Le_SubMulS (n := n) (m := m) (i := i)
  simp [this]


-- created on 2025-05-07
-- updated on 2026-12-10
