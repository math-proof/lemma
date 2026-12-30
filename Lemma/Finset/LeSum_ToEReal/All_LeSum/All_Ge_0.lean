import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
open BoundedInterval EReal


/--
[EReal.tsum_le_of_sum_range_le](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_1.lean)
-/
@[path]
private lemma main
  {f : ℕ → ℝ}
  {c : EReal}
-- given
  (h_f : ∀ n, f n ≥ 0)
  (h : ∀ N, (∑ i ∈ Finset.range N, f i : EReal) ≤ c) :
-- imply
  ∑' n, (f n).toEReal ≤ c :=
-- proof
  EReal.tsum_le_of_sum_range_le h_f h


-- created on 2026-10-22
-- updated on 2026-12-30

-- of-removal: relocated from Finset/LeTSum_ToEReal/of/All_LeSum/All_Ge_0.lean; canonical section recomputed.
-- h_f : f n ≥ 0 (literal-comparison applied; hopped Le0->Ge_0). open-merge + binder-math-name applied.
-- range-binder lint kept as-is: `∑ i ∈ Finset.range N` must NOT become `∑ i < N` here (the EReal coercion is only prop-eq, breaks tsum_le_of_sum_range_le).
