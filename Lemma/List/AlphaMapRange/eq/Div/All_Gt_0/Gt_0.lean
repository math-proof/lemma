import Lemma.List.AlphaMapRange.eq.Div.All_ImpLe1_ImpLtS.Lt0
open Finset Continuant List


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h : ∀ i < n, x i > 0) :
-- imply
  alpha ((List.range n).map x) = H x n / K x n :=
-- proof
  AlphaMapRange.eq.Div.All_ImpLe1_ImpLtS.Lt0 x h₀ (fun j _ h2 => h j h2)


-- created on 2026-12-27
