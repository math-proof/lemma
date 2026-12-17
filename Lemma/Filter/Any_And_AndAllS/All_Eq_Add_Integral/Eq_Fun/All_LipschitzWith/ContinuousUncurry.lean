import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.ODE.PicardIteration


/--
[PicardIteration](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/PicardIteration.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ : ℝ}
  {x₀ : E}
  {L : NNReal}
  {u : ℕ → ℝ → E}
-- given
  (h₀ : Continuous f.uncurry)
  (h₁ : ∀ t, LipschitzWith L (f t))
  (h₂ : u 0 = fun _ => x₀)
  (h₃ : ∀ n t, u (n + 1) t = x₀ + ∫ s in t₀..t, f s (u n s)) :
-- imply
  ∃ x : ℝ → E, x t₀ = x₀ ∧ (∀ t, HasDerivAt x (f t (x t)) t) ∧
    ∀ t, Filter.Tendsto (fun n => u n t) Filter.atTop (nhds (x t)) := by
-- proof
  apply ODE.PicardIterationWanted.picard_iterates_converge f t₀ x₀ L h₀ h₁ u h₂ h₃

/--
[PicardIteration](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/PicardIteration.lean)
-/
@[path]
private lemma picard_iterates_tendsto_of_has_deriv_at_is
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E}
  {t₀ : ℝ}
  {x₀ : E}
  {L : NNReal}
  {u : ℕ → ℝ → E}
  {y : ℝ → E}
-- given
  (h₀ : Continuous f.uncurry)
  (h₁ : ∀ t, LipschitzWith L (f t))
  (h₂ : u 0 = fun _ => x₀)
  (h₃ : ∀ n t, u (n + 1) t = x₀ + ∫ s in t₀..t, f s (u n s))
  (h₄ : y t₀ = x₀)
  (h₅ : ∀ t, HasDerivAt y (f t (y t)) t) :
-- imply
  ∀ t, Filter.Tendsto (fun n => u n t) Filter.atTop (nhds (y t)) := by
-- proof
  apply ODE.PicardIterationWanted.picard_iterates_tendsto_of_hasDerivAt
    f t₀ x₀ L h₀ h₁ u h₂ h₃ y h₄ h₅

/--
[PicardIteration](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/ODE/PicardIteration.lean)
-/
@[path]
private lemma picard_iterates_step_estimate_le
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E}
  {t₀ M : ℝ}
  {x₀ : E}
  {L : NNReal}
  {u : ℕ → ℝ → E}
-- given
  (h₀ : Continuous f.uncurry)
  (h₁ : ∀ t, LipschitzWith L (f t))
  (h₂ : u 0 = fun _ => x₀)
  (h₃ : ∀ n t, u (n + 1) t = x₀ + ∫ s in t₀..t, f s (u n s))
  (h₄ : ∀ s, ‖f s x₀‖ ≤ M) :
-- imply
  ∀ n t, ‖u (n + 1) t - u n t‖ ≤
    M * (L : ℝ) ^ n * |t - t₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
-- proof
  apply ODE.PicardIterationWanted.picard_iterates_step_estimate f t₀ x₀ L h₀ h₁ u h₂ h₃ M h₄


-- created on 2026-10-10
-- updated on 2026-12-17
