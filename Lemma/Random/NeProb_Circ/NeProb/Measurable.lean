import Lemma.Measure.EqRnDeriv_Count
import Instance.Probability.SinglePSpaceMeasurable
import Syntax.Term.Prob_Brace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Def.Probability.SymbolicProbability
import Syntax.Probability.Probability.LiftRV
import Def.Probability.JointRv
import Def.Macro.MacroMTerm.ArraySyntax
import Syntax.Term.Prob_Joint
import Syntax.Term.Prob_CondJointS
import Syntax.Term.Prob_Cond_AndEqS
import Syntax.Term.Prob_AndEqS
import Syntax.Term.Prob_CondAndSEqS
import Syntax.Term.Prob_CondAndEqS
open MeasureTheory Measure Random


/--
If the point mass of `x = «\sf{x}»` is nonzero and `g` is measurable, then the
point mass of `g ∘ x = g «\sf{x}»` is nonzero. The atom
`x ⁻¹' {«\sf{x}»}` is contained in `(g ∘ x) ⁻¹' {g «\sf{x}»}`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure α] [CountableMeasure β]
  [Countable α] [Countable β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α}
  {g : α → β}
-- given
  («\sf{x}» : α)
  (hg : Measurable g)
  (hx : Fact (Measurable x))
  (h : ℙ[π](x = «\sf{x}») ≠ 0) :
-- imply
  have : SinglePSpace π (g ∘ x) :=
    SinglePSpacePi.Measurable (hg.comp hx.out)
  π.prob (g ∘ x) (g «\sf{x}») ≠ 0 := by
-- proof
  intro hPg
  let y : Ω → β := g ∘ x
  have hpre : x ⁻¹' {«\sf{x}»} ⊆ y ⁻¹' {g «\sf{x}»} := by
    intro ω hω
    simp only [y, Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    apply congrArg g hω
  have hmass_v :
    (π.map x).rnDeriv ReferenceMeasure.measure «\sf{x}» = π (x ⁻¹' {«\sf{x}»}) := by
    rw [CountableMeasure.measure_eq_count, EqRnDeriv_Count (μ := π.map x) «\sf{x}»,
      Measure.map_apply_of_aemeasurable hx.out.aemeasurable (measurableSet_singleton «\sf{x}»)]
  have hmass_gv :
    (π.map y).rnDeriv ReferenceMeasure.measure (g «\sf{x}») =
      π (y ⁻¹' {g «\sf{x}»}) := by
    rw [CountableMeasure.measure_eq_count (α := β), EqRnDeriv_Count (μ := π.map y) (g «\sf{x}»),
      Measure.map_apply_of_aemeasurable (hg.comp hx.out).aemeasurable
        (measurableSet_singleton (g «\sf{x}»))]
  have hxv : π (x ⁻¹' {«\sf{x}»}) ≠ 0 := by
    rwa [Measure.prob, hmass_v] at h
  by_contra h0
  rw [Measure.prob, hmass_gv] at h0
  apply hxv
  apply measure_mono_null hpre h0


-- created on 2026-10-23
-- updated on 2026-12-12
