module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory Filter
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fatou_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/FatouLemma.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace α}
  {μ : Measure α}
  {f : ℕ → α → ENNReal}
-- given
  (hf : ∀ n, Measurable (f n)) :
-- imply
  ∫⁻ a, liminf (fun n => f n a) atTop ∂μ ≤ liminf (fun n => ∫⁻ a, f n a ∂μ) atTop :=
-- proof
  MeasureTheory.lintegral_liminf_le hf


/--
[fatou_lemma](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/FatouLemma.lean)
-/
public abbrev fatou_lemma := @_root_.main

/--
[fatou_lemma'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/FatouLemma.lean)
-/
@[path]
private lemma fatou_lemma'_path
  {m : MeasurableSpace α}
  {μ : Measure α}
  {f : ℕ → α → ENNReal}
-- given
  (hf : ∀ n, AEMeasurable (f n) μ) :
-- imply
  ∫⁻ a, liminf (fun n => f n a) atTop ∂μ ≤ liminf (fun n => ∫⁻ a, f n a ∂μ) atTop :=
-- proof
  MeasureTheory.lintegral_liminf_le' hf


-- created on 2026-10-23
-- updated on 2026-12-30