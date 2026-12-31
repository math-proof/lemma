module
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Buildings.code.CoxeterGroup.ParabolicPositivity
open Finset BigOperators CoxeterGroup


/--
[wordSigma_linear_combination](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParabolicPositivity.lean)
-/
@[path]
private lemma wordSigma_linear_combination_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {h₀ : List B}
  {v : B → ℝ}
-- given
  (h₁ : s ≠ t)
  (h₂ : ∀ u, u ≠ s → u ≠ t → v u = 0) :
-- imply
  wordSigma M h₀ v = v s • wordSigma M h₀ (e s) + v t • wordSigma M h₀ (e t) := by
-- proof
  apply CoxeterGroup.wordSigma_linear_combination M s t h₁ h₀ v h₂

/--
[alternating_word_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParabolicPositivity.lean)
-/
@[path]
private lemma alternating_word_canonical_eq
  [DecidableEq B]
  [Fintype B]
  {s t : B}
  {h₀ : List B}
-- given
  (h₁ : s ≠ t)
  (h₃ : ∀ b ∈ h₀, b = s ∨ b = t)
  (h₄ : List.IsChain (· ≠ ·) h₀)
  (h₅ : h₀ = [] ∨ (∃ h : h₀ ≠ [], h₀.getLast h = t)) :
-- imply
  (∃ k, h₀ = altWordEven s t k) ∨ (∃ k, h₀ = t :: altWordEven s t k) := by
-- proof
  apply CoxeterGroup.alternating_word_canonical s t h₁ h₀ h₃ h₄ h₅

/--
[parabolic_pos_of_canon](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParabolicPositivity.lean)
-/
@[path]
private lemma parabolic_pos_of_canon_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {h₀ : List B}
-- given
  (h₁ : s ≠ t)
  (h₆ : h₀.length < M s t ∨ M s t = 0)
  (h₇ : (∃ k, h₀ = altWordEven s t k) ∨ (∃ k, h₀ = t :: altWordEven s t k)) :
-- imply
  IsPositive (wordSigma M h₀ (e s)) := by
-- proof
  apply CoxeterGroup.parabolic_pos_of_canon M s t h₁ h₀ h₆ h₇

/--
[parabolic_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParabolicPositivity.lean)
-/
@[path]
private lemma parabolic_pos_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {h₀ : List B}
-- given
  (h₁ : s ≠ t)
  (h₃ : ∀ b ∈ h₀, b = s ∨ b = t)
  (h₆ : h₀.length < M s t ∨ M s t = 0)
  (h₄ : List.IsChain (· ≠ ·) h₀)
  (h₅ : h₀ = [] ∨ (∃ h : h₀ ≠ [], h₀.getLast h = t)) :
-- imply
  IsPositive (wordSigma M h₀ (e s)) := by
-- proof
  apply CoxeterGroup.parabolic_pos M s t h₁ h₀ h₃ h₆ h₄ h₅

/--
[parabolic_pos_vector_of_both_positive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/ParabolicPositivity.lean)
-/
@[path]
private lemma main
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {h₀ : List B}
  {v : B → ℝ}
-- given
  (h₁ : s ≠ t)
  (h₈ : IsPositive (wordSigma M h₀ (e s)))
  (h₉ : IsPositive (wordSigma M h₀ (e t)))
  (w : IsPositive v)
  (h₂ : ∀ u, u ≠ s → u ≠ t → v u = 0) :
-- imply
  IsPositive (wordSigma M h₀ v) := by
-- proof
  apply CoxeterGroup.parabolic_pos_vector_of_both_positive M s t h₁ h₀ h₈ h₉ v w h₂


-- created on 2026-10-23
-- updated on 2026-12-31
