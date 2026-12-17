import Def.Data.Vector.Basic
import Def.FunctionFinMul.FunctionFin_Function
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector
open Nat


@[path]
private lemma main
-- given
  (v : List.Vector α (m * n))
  (i : Fin m) :
-- imply
  v.unflatten[i].val = (v.array_slice (i * n) n).val := by
-- proof
  simp [List.Vector.unflatten]
  simp [List.Vector.range]
  simp [GetElem.getElem]
  simp [List.Vector.get]
  congr
  ·
    rw [EqMin_SubMulS]
  ·
    grind

@[path]
private lemma Fun
-- given
  (v : Fin (m * n) → α)
  (i : Fin m) :
-- imply
  v.unflatten[i].val = (v.array_slice (i * n) n).val := by
-- proof
  have h : min n (m * n - ↑i * n) = n := by
    rw [Nat.mul_comm m n, Nat.mul_comm (↑i) n, Nat.EqMin_SubMulS.left]
  simp only [Function.val]
  rw [List.ofFn_congr h, List.ofFn_inj]
  funext j
  simp only [Function.array_slice]
  apply congrArg v
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mul_comm]
  omega


-- created on 2025-05-10
-- updated on 2026-11-29
