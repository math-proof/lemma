import Def.LinearAlgebra.Matrix.Permutation
import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix


@[path]
private lemma main
  {n : ℕ}
  {S : Set (Fin (n + 1) → ℂ)}
  {w : Fin (n + 1) → Fin (n + 1) → ℂ ^ [(n + 1), (n + 1)]}
  {i j : Fin (n + 1)}
-- given
  (h₀ : ∀ i j, w i j = swapMatrix i j)
  (h₁ : ∀ j, ∀ x ∈ S, w 0 j *ᵥ x ∈ S) :
-- imply
  ∀ x ∈ S, w i j *ᵥ x ∈ S := by
-- proof
  have mulv : ∀ (a c : Fin (n + 1)) (y : Fin (n + 1) → ℂ), swapMatrix a c *ᵥ y = y ∘ Equiv.swap a c := by
    intro a c y
    funext r
    rw [Matrix.mulVec, dotProduct]
    simp only [swapMatrix, Matrix.of_apply, KroneckerDelta]
    rw [Finset.sum_eq_single (Equiv.swap a c r)]
    · simp
    ·
      intro k _ hk
      simp [Ne.symm hk]
    ·
      intro hx
      exact absurd (Finset.mem_univ _) hx
  have h1 : ∀ k, ∀ x ∈ S, x ∘ Equiv.swap 0 k ∈ S := fun k x hx => by
    rw [← mulv, ← h₀]
    exact h₁ k x hx
  intro x hx
  rw [h₀, mulv]
  if hji : j = i then
    rwa [hji, Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
  else if hi0 : i = 0 then
    rw [hi0]
    exact h1 j x hx
  else if hj0 : j = 0 then
    rw [hj0, Equiv.swap_comm]
    exact h1 i x hx
  else
    have key : x ∘ Equiv.swap i j = ((x ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i := by
      funext c
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [key]
    exact h1 i _ (h1 j _ (h1 i x hx))


-- created on 2020-08-25
