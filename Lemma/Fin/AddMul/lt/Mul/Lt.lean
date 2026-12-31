module
public import Lemma.Nat.AddMul.lt.Mul
open Nat
public section


@[path]
private lemma main
-- given
  (h : i < m)
  (j : Fin n) :
-- imply
  i * n + j < m * n := by
-- proof
  let i : Fin m := ⟨i, h⟩
  have := AddMul.lt.Mul i j
  simp_all
  assumption

alias Nat.AddMul.lt.Mul.of.Lt := Fin.AddMul.lt.Mul.Lt


-- created on 2025-05-31
-- updated on 2026-12-04
