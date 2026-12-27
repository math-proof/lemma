import Initialize.Tactic.Attr.Basic
import Def.LinearAlgebra.Matrix.Permutation
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Mathlib.Algebra.Ring.Defs


@[path]
private lemma main
  [AddMonoidWithOne α]
-- given
  (i₀ j₀ i j : Fin n) :
-- imply
  (swapMatrix (α := α) i₀ j₀)[i][j] =
    if i = j₀ then
      ((j = i₀ : Bool).toNat : α)
    else if i = i₀ then
      ((j = j₀ : Bool).toNat : α)
    else
      ((j = i : Bool).toNat : α) := by
-- proof
  simp only [swapMatrix, GetElem.getElem, Matrix.of_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [ Bool.toNat, eq_comm]


-- created on 2026-10-31
-- updated on 2026-12-27
