import Def.FunctionFin.Fin
import Initialize.Tactic.Attr.Basic
import Mathlib.Basic.Real.Basic
import Theorem.GetElem.EqGet.Fin.FunctionFin


@[path]
private lemma main
  [NeZero (n : ℕ)]
  {x : Fin n → ℝ}
  {M : Fin n}
-- given
  (h : M = x.finArgmax) :
-- imply
  ∀ k : Fin n, (k : ℕ) < (M : ℕ) → x[M] > x[k] := by
-- proof
  subst h
  intro k hk
  have hm : x.finArgmax ∈ Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i] :=
    Finset.min'_mem _ _
  by_contra! he
  apply not_le_of_gt (show k < x.finArgmax from hk)
  exact Finset.min'_le _ _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j => ((Finset.mem_filter.mp hm).2 j).trans he⟩)


-- created on 2023-11-05
-- updated on 2026-12-21
