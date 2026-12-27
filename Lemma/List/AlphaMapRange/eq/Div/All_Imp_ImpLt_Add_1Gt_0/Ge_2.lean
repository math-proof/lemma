import Lemma.List.AlphaMapRange.eq.Div.All_ImpLe1_ImpLtS.Lt0
open Finset Continuant List


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h₀ : n ≥ 2)
  (h : ∀ j, 1 ≤ j → j < n + 1 → x j > 0) :
-- imply
  alpha ((List.range n).map x) = H x n / K x n :=
-- proof
  AlphaMapRange.eq.Div.All_ImpLe1_ImpLtS.Lt0 x (by omega) (fun j h1 h2 => h j h1 (by omega))


-- created on 2026-12-27
