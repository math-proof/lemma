module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m b : ℕ}
  {r : Fin m → ℕ}
-- given
  (h_b : b > 0)
  (h_br : ∀ h : Fin m, b ≤ r[h])
  (i : RothMvIndex m) :
-- imply
  rothMvWeight r i ≤ (rothMvOrder i : ℝ) / b := by
-- proof
  unfold rothMvWeight rothMvOrder
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro h _
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
  ·
    exact_mod_cast h_b
  ·
    exact_mod_cast h_br h


-- created on 2026-10-21
-- updated on 2026-11-29
