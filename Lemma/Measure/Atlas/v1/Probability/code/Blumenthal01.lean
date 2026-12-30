module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.Probability.code.Blumenthal01
open MeasureTheory MeasurableSpace Filtration ProbabilityTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[germSigmaAlgebraZero_eq_iInf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/Blumenthal01.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace Ω}
  {𝓕 : Filtration NNReal m} :
-- imply
  germSigmaAlgebraZero 𝓕 = ⨅ t > (0 : NNReal), 𝓕 t :=
-- proof
  rfl


/--
[germSigmaAlgebraZero_eq_iInf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/Blumenthal01.lean)
-/
public abbrev ProbabilityTheory.germSigmaAlgebraZero_eq_iInf := @_root_.main



/--
[germSigmaAlgebraZero_le_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/Blumenthal01.lean)
-/
@[path]
private lemma germSigmaAlgebraZero_le_of_pos_path
  {m : MeasurableSpace Ω}
  {𝓕 : Filtration NNReal m}
  {t : NNReal}
-- given
  (ht : 0 < t) :
-- imply
  germSigmaAlgebraZero 𝓕 ≤ 𝓕 t := by
-- proof
  rw [main]
  exact iInf₂_le t ht
/- For Brownian motion, every component `𝓕 s` of the filtration (with `s > 0`)
is independent of the germ σ-algebra at `0`. This is a Markov-property
consequence of the independent-increments property and is the main ingredient
in the proof of Blumenthal's 0-1 law. -/


-- created on 2026-10-23
-- updated on 2026-12-30