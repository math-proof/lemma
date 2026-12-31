import Structure.ForwardSolvesCriticEquation.Continuous.All_FunctionLe0_HasDerivWithinAt_Critic_velocity
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {m : ℕ}
  {A : ℝ → Matrix (Fin m) (Fin m) ℝ}
  {b : ℝ → EuclideanVec m}
  {w : ℝ → EuclideanVec m}
-- given
  (h₀ : SolvesCriticEquation A b w) :
-- imply
  ForwardSolvesCriticEquation A b w := by
-- proof
  exact ⟨continuous_iff_continuousAt.2 fun t => (h₀.hasDeriv t).continuousAt, fun t _ => (h₀.hasDeriv t).hasDerivWithinAt⟩


-- created on 2026-09-26
