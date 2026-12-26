module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory Filter Set
open scoped ENNReal Topology


/--
[first_borel_cantelli](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BorelCantelli.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace Ω}
  {μ : Measure Ω}
  {A : ℕ → Set Ω}
-- given
  (h_A : ∑' n, μ (A n) ≠ ⊤) :
-- imply
  μ (limsup A atTop) = 0 :=
-- proof
  measure_limsup_atTop_eq_zero h_A

/--
[first_borel_cantelli](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/BorelCantelli.lean)
-/
public abbrev first_borel_cantelli := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
