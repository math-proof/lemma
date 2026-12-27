import Lemma.Nat.EqGetIndex.of.Any_Eq
open Nat


@[path]
private lemma main
  {n i j : ℕ}
  {x : ℕ → ℤ}
-- given
  (h : (Finset.range n).image x = Finset.Ico 0 (n : ℤ))
  (h_i : i < n)
  (h_j : j < n) :
-- imply
  (if IndexOf.index (i : ℤ) x n = IndexOf.index (j : ℤ) x n then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
-- proof
  have ex : ∀ t : ℕ, t < n → ∃ k < n, x k = (t : ℤ) := by
    intro t ht
    have hm : (t : ℤ) ∈ (Finset.range n).image x := by
      rw [h, Finset.mem_Ico]
      exact ⟨by omega, by omega⟩
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp hm
    exact ⟨k, Finset.mem_range.mp hk, e⟩
  if hij : i = j then
    subst hij
    simp
  else
    rw [ite_eq_right hij, ite_eq_right]
    intro e
    apply hij
    have := congrArg x e
    rw [EqGetIndex.of.Any_Eq (ex i h_i), EqGetIndex.of.Any_Eq (ex j h_j)] at this
    exact_mod_cast this


-- created on 2020-10-27
