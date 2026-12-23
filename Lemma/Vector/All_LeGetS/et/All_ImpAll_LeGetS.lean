import Def.FunctionFin.Fin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [NeZero (n : ℕ)] [LinearOrder α]
-- given
  (x : Fin n → α) :
-- imply
  (∀ j : Fin n, x[j] ≤ x[x.Argmax]) ∧
    ∀ i : Fin n, (∀ j : Fin n, x[j] ≤ x[i]) → x.Argmax ≤ i := by
-- proof
  have h : x.Argmax ∈ Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i] :=
    Finset.min'_mem _ _
  exact ⟨(Finset.mem_filter.mp h).2, fun i hi =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩


-- created on 2026-12-23
