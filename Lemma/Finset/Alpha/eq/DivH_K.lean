import Theorem.Data.Set.Sets
import Lemma.List.AlphaMapRangeAdd_1.eq.Div.All_Lt0
open Finset Continuant List


@[path]
private lemma positive
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h : ∀ i, x i > 0) :
-- imply
  alpha ((List.range n).map x) = H x n / K x n := by
-- proof
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact AlphaMapRangeAdd_1.eq.Div.All_Lt0 x h m


-- created on 2020-09-20
