module
public import Lemma.Fin.AddMul.lt.Mul.Lt
public import Initialize.Tactic.Attr.Basic
open Nat Fin
public section


@[path]
private lemma main
  {m n : ℕ}
-- given
  (h₀ : i < m)
  (h₁ : j  < n) :
-- imply
  i * n + j < m * n := by
-- proof
  let j : Fin n := ⟨j, h₁⟩
  have := AddMul.lt.Mul.Lt h₀ j
  simp_all
  assumption


-- created on 2025-06-14
-- updated on 2026-11-30
