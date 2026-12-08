import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.GetMul.eq.MulGetS
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (h : i < n)
  (a b : List.Vector α n) :
-- imply
  (a * b)[i] = a[i] * b[i] := by
-- proof
  let i' : Fin n := ⟨i, h⟩
  have h_i : i' = i := rfl
  have := GetMul.eq.MulGetS a b i'
  simp_all

@[path]
private lemma Fun
  [Mul α]
-- given
  (h : i < n)
  (a b : Fin n → α) :
-- imply
  (a * b)[i] = a[i] * b[i] := by
-- proof
  change (a * b) ⟨i, h⟩ = a ⟨i, h⟩ * b ⟨i, h⟩
  rfl


-- created on 2025-07-03
-- updated on 2026-11-30
