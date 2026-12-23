import Theorem.Data.Set.Sets
import Lemma.List.AlphaMapRangeAdd_1.eq.Div.All_Lt0
open Finset Continuant List


@[path]
private lemma induct
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (_h₀ : n ≥ 2)
  (h : ∀ i, x i > 0) :
-- imply
  alpha ((List.range (n + 1)).map x) = H x (n + 1) / K x (n + 1) := by
-- proof
  exact AlphaMapRangeAdd_1.eq.Div.All_Lt0 x h n


-- created on 2020-09-19
