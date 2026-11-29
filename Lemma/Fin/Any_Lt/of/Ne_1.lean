module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
[perm_exists_gt_of_ne_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/Valuation/DVRInstances.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {σ : Equiv.Perm (Fin m)}
-- given
  (hσ : σ ≠ 1) :
-- imply
  ∃ i : Fin m, i < σ i := by
-- proof
  by_contra hall
  push Not at hall
  apply hσ
  apply Equiv.ext
  intro i
  apply le_antisymm (hall i)
  by_contra hlt
  push Not at hlt
  have hsum_eq : ∑ j : Fin m, (σ j).val = ∑ j : Fin m, j.val :=
    Equiv.sum_comp σ (fun j : Fin m => j.val)
  have hsum_lt : ∑ j : Fin m, (σ j).val < ∑ j : Fin m, j.val :=
    Finset.sum_lt_sum (fun j _ => (hall j : (σ j).val ≤ j.val))
      ⟨i, Finset.mem_univ _, (hlt : (σ i).val < i.val)⟩
  linarith


-- created on 2026-10-24
-- updated on 2026-11-29
