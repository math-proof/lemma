module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.Probability.code.UIEquivalences
open MeasureTheory TheoryOfProbability3
open scoped MeasureTheory NNReal ENNReal


public abbrev TheoryOfProbability3.textbookUI'_iff_uniformIntegrable
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ} :
-- imply
  TextbookUniformlyIntegrable' f μ ↔ UniformIntegrable f 1 μ := by
-- proof
  rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  constructor
  ·
    rintro ⟨hmeas, htail⟩
    refine ⟨hmeas, ?_⟩
    intro ε hε
    if htop : ε = ∞ then
      exact ⟨0, fun _ => htop ▸ le_top⟩
    else
      have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨C, hC⟩ := htail ε.toReal hεr
      exact ⟨C, fun i => (hC i).trans ENNReal.ofReal_toReal_le⟩
  ·
    rintro ⟨hmeas, htail⟩
    refine ⟨hmeas, ?_⟩
    intro ε hε
    exact htail (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)

public abbrev TheoryOfProbability3.textbookUI_iff_bound_and_unifAbsCont
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ} :
-- imply
  TextbookUniformlyIntegrable' f μ ↔ (∀ i, AEStronglyMeasurable (f i) μ) ∧ UnifAbsContIntegrals f μ ∧ UnifL1Bound f μ := by
-- proof
  rw [textbookUI'_iff_uniformIntegrable]
  constructor
  ·
    intro h
    exact ⟨h.aestronglyMeasurable, h.1, h.2⟩
  ·
    rintro ⟨_, hU, hB⟩
    exact ⟨hU, hB⟩

public abbrev TheoryOfProbability3.TextbookUniformlyIntegrable'.unifL1Bound
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  UnifL1Bound f μ :=
-- proof
  (textbookUI_iff_bound_and_unifAbsCont.mp h).2.2

public abbrev TheoryOfProbability3.TextbookUniformlyIntegrable'.unifAbsContIntegrals
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  UnifAbsContIntegrals f μ :=
-- proof
  (textbookUI_iff_bound_and_unifAbsCont.mp h).2.1

public abbrev TheoryOfProbability3.TextbookUniformlyIntegrable'.aEStronglyMeasurable'
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  ∀ i, AEStronglyMeasurable (f i) μ :=
-- proof
  (textbookUI_iff_bound_and_unifAbsCont.mp h).1


/--
[textbookUI'_iff_uniformIntegrable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/UIEquivalences.lean)
-/
@[path]
private lemma main
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ} :
-- imply
  TextbookUniformlyIntegrable' f μ ↔ UniformIntegrable f 1 μ :=
-- proof
  TheoryOfProbability3.textbookUI'_iff_uniformIntegrable

/--
[textbookUI_iff_bound_and_unifAbsCont](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/UIEquivalences.lean)
-/
@[path]
private lemma textbookUI_iff_bound_and_unifAbsCont
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ} :
-- imply
  TextbookUniformlyIntegrable' f μ ↔ (∀ i, AEStronglyMeasurable (f i) μ) ∧ UnifAbsContIntegrals f μ ∧ UnifL1Bound f μ :=
-- proof
  TheoryOfProbability3.textbookUI_iff_bound_and_unifAbsCont

/--
[TextbookUniformlyIntegrable'.unifL1Bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/UIEquivalences.lean)
-/
@[path]
private lemma unifL1Bound
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  UnifL1Bound f μ :=
-- proof
  TheoryOfProbability3.TextbookUniformlyIntegrable'.unifL1Bound h

/--
[TextbookUniformlyIntegrable'.unifAbsContIntegrals](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/UIEquivalences.lean)
-/
@[path]
private lemma unifAbsContIntegrals
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  UnifAbsContIntegrals f μ :=
-- proof
  TheoryOfProbability3.TextbookUniformlyIntegrable'.unifAbsContIntegrals h

/--
[TextbookUniformlyIntegrable'.aEStronglyMeasurable'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/UIEquivalences.lean)
-/
@[path]
private lemma aEStronglyMeasurable'
  {m : MeasurableSpace α} {μ : Measure α} [IsFiniteMeasure μ]
  {f : ι → α → ℝ}
-- given
  (h : TextbookUniformlyIntegrable' f μ) :
-- imply
  ∀ i, AEStronglyMeasurable (f i) μ :=
-- proof
  TheoryOfProbability3.TextbookUniformlyIntegrable'.aEStronglyMeasurable' h


-- created on 2026-10-23
-- updated on 2026-12-13
