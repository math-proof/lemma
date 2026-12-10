import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma temporal_difference_residual
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma a_function
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma a_function_2
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma q_function
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma v_function
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma temporal_difference_residual_2
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]

@[path]
private lemma v_function_2
  {γ r V Q : ℝ}
-- given
  (h₀ : γ < 1)
  (h₁ : Q = (1 - γ) * r + γ * V) :
-- imply
  Q - γ * V = (1 - γ) * r ∧ 1 - γ > 0 := by
-- proof
  constructor
  ·
    rw [h₁]
    ring
  ·
    linarith [h₀]


-- created on 2023-04-12
-- updated on 2026-12-10
