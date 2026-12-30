import Lemma.Real.Lt0.All_ImpLe1_ImpLtS.Lt0
open Finset Continuant Real


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h : ∀ i, i ≥ 1 → i < n → x i > 0) :
-- imply
  K x n > 0 :=
-- proof
  Lt0.All_ImpLe1_ImpLtS.Lt0 x n h₀ h


-- created on 2020-09-15
