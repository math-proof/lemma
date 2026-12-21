module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m k : ℕ}
  {r : Fin m → ℕ}
-- given
  (i : RothMvIndex m)
  (h_k : k > 0)
  (h_r : ∀ h : Fin m, r[h] > 0) :
-- imply
  rothMvWeight (fun h ↦ k * r[h]) i = rothMvWeight r i / k := by
-- proof
  unfold rothMvWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast h_k.ne'
  have hrR : (r[h] : ℝ) ≠ 0 := by exact_mod_cast (h_r h).ne'
  have hrh : (r[h] : ℝ) = (r h : ℝ) := rfl
  push_cast
  rw [hrh]
  field_simp


-- created on 2026-10-21
-- updated on 2026-11-29
