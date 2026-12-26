import Def.Real.Real.Real
import Initialize.Tactic.Attr.Basic


/-- The shifted exponential linear unit is strictly positive at the default scale. -/
@[path]
private lemma main
  {x : ℝ} :
-- imply
  x.elu + 1 > 0 := by
-- proof
  unfold Real.elu
  split
  ·
    simp
    apply Real.exp_pos
  · exact add_pos_of_nonneg_of_pos (le_of_not_gt ‹¬ x < 0›) zero_lt_one


-- created on 2026-12-25
