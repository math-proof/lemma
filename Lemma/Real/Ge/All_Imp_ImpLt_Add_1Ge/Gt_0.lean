import Lemma.Real.Lt0.All_ImpLe1_ImpLtS.Lt0
open Finset Continuant Real


@[path]
private lemma main
  {n : ℕ}
  {x : ℕ → ℝ}
-- given
  (h₀ : n > 0)
  (h : ∀ i, i ≥ 1 → i < n + 1 → x i ≥ 1) :
-- imply
  K x (n + 1) ≥ K x n := by
-- proof
  obtain (hn | hn) := n.lt_or_ge 2
  ·
    have : n > 0 := h₀
    obtain rfl : n = 1 := by omega
    have := h 1 le_rfl (by omega)
    show K x 1 * x 1 + K x 0 ≥ K x 1
    rw [show K x 1 = 1 from rfl, show K x 0 = 0 from rfl]
    linarith
  ·
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    apply le_of_lt
    have hp : ∀ i, 1 ≤ i → i < m + 3 → 0 < x i := fun i h1 h2 => by linarith [h i h1 (by omega)]
    have k1 := Lt0.All_ImpLe1_ImpLtS.Lt0 x (m + 1) (by omega) (fun i h1 h2 => hp i h1 (by omega))
    have k2 := Lt0.All_ImpLe1_ImpLtS.Lt0 x (m + 2) (by omega) (fun i h1 h2 => hp i h1 (by omega))
    have hx := h (m + 2) (by omega) (by omega)
    show K x (m + 2) * x (m + 2) + K x (m + 1) > K x (m + 2)
    nlinarith


-- created on 2020-09-16
