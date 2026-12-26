module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory ProbabilityTheory Filter


/--
[second_Borel_Cantelli](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BorelCantelliSecond.lean)
-/
@[path]
private lemma main
  {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω}
  {A : ℕ → Set Ω}
-- given
  (h_m : ∀ n, MeasurableSet (A n))
  (h_indep : iIndepSet A μ)
  (h_sum : ∑' n, μ (A n) = ⊤) :
-- imply
  μ (limsup A atTop) = 1 :=
-- proof
  measure_limsup_eq_one h_m h_indep h_sum

/--
[second_Borel_Cantelli](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BorelCantelliSecond.lean)
-/
public abbrev second_Borel_Cantelli := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
