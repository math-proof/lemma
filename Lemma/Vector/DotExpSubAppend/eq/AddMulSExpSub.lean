import Mathlib
import Def.Function.Function
import Instance.Data.Fin.Dot
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Initialize.Tactic.Attr.Basic
import Theorem.GetElem.EqGet.Fin.FunctionFin
open scoped BigOperators


@[path]
private lemma main
-- given
  (x y : Fin n → ℝ)
  (m s v : ℝ) :
-- imply
  let M := m ⊔ s
  (x ++ ![s] - M).exp ⬝ᵥ (y ++ ![v]) =
    (m - M).exp * (x - m).exp ⬝ᵥ y + (s - M).exp * v := by
-- proof
  dsimp only
  change (∑ i : Fin (n + 1), ((x ++ ![s])[i] - m ⊔ s).exp * (y ++ ![v])[i]) = (m - m ⊔ s).exp * (∑ i : Fin n, (x[i] - m).exp * y[i]) + (s - m ⊔ s).exp * v
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [GetElem.fin, HAppend.hAppend, Fin.append_right_eq_snoc, Matrix.cons_val_zero, Fin.snoc_castSucc, Fin.snoc_last]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring


-- created on 2026-12-25
