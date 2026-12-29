import Lemma.Measure.EqRnDeriv_Count
import Lemma.Random.SinglePSpacePi.Measurable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Lemma.Measure.Count.eq.ProdCountS
import Class.Probability.Rv
import Instance.Probability.Rv
import Instance.CountableMeasure.FunctionFin
import Instance.CountableMeasure.Prod
import Syntax.Term.Prob_Brace
import Mathlib.MeasureTheory.Measure.Prod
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
If a joint point mass `x = v ∧ y = w` is nonzero, then the point mass of any
joint measurable slices (`g` on the value of `x`, `k` on the value of `y`, e.g.
prefix slices) at `(g v, k w)` is nonzero: the sliced atom's preimage contains
the original atom's preimage.

Python: Random.Ne_0.of.Ne_0.joint_slice.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [μ : ReferenceMeasure α] [ν : ReferenceMeasure β]
  [μ' : ReferenceMeasure α'] [ν' : ReferenceMeasure β']
  [Countable α] [Countable β]
  [Countable α'] [Countable β']
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  [MeasurableSingletonClass α'] [MeasurableSingletonClass β']
  {x : Ω → α} {y : Ω → β}
  {π : Measure Ω} [SinglePSpace π (x, y)]
  {g : α → α'} {k : β → β'}
  {v : α} {w : β}
-- given
  (hα : μ.measure = Measure.count)
  (hβ : ν.measure = Measure.count)
  (hα' : μ'.measure = Measure.count)
  (hβ' : ν'.measure = Measure.count)
  (hx : Measurable x)
  (hy : Measurable y)
  (hg : Measurable g)
  (hk : Measurable k)
  (h : ℙ[π](x = v ∧ y = w) ≠ 0) :
-- imply
  have : ReferenceMeasure.measure (α := α × β) = Measure.count := by
    change (μ.measure).prod
      ν.measure = Measure.count
    rw [hα, hβ, ← Count.eq.ProdCountS]
  have : ReferenceMeasure.measure (α := α' × β') = Measure.count := by
    change (μ'.measure).prod
      ν'.measure = Measure.count
    rw [hα', hβ', ← Count.eq.ProdCountS]
  have : SinglePSpace π (g ∘ x, k ∘ y) := by
    let : CountableMeasure α' := { measure_eq_count := hα' }
    let : CountableMeasure β' := { measure_eq_count := hβ' }
    let : CountableMeasure (α' × β') := instCountableMeasureProd
    exact SinglePSpacePi.Measurable ((hg.comp hx).prodMk (hk.comp hy))
  π.prob (g ∘ x, k ∘ y) (g v, k w) ≠ 0 := by
-- proof
  intro href href' _
  let z : Ω → α' × β' := (g ∘ x, k ∘ y)
  have hxym : AEMeasurable (x, y) π :=
    (hx.prodMk hy).aemeasurable
  have hzm : AEMeasurable z π :=
    ((hg.comp hx).prodMk (hk.comp hy)).aemeasurable
  have hpre : (x, y) ⁻¹' {(v, w)} ⊆ z ⁻¹' {(g v, k w)} := by
    intro ω hω
    simp only [z, JointRandomSymbol, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq] at hω ⊢
    exact ⟨congrArg g hω.1, congrArg k hω.2⟩
  have hmass_vw :
    (π.map (x, y)).rnDeriv ReferenceMeasure.measure (v, w) =
      π ((x, y) ⁻¹' {(v, w)}) := by
    rw [href, EqRnDeriv_Count (μ := π.map (x, y)) (v, w),
      Measure.map_apply_of_aemeasurable hxym (measurableSet_singleton (v, w))]
  have hmass_gvkw :
    (π.map z).rnDeriv ReferenceMeasure.measure (g v, k w) =
      π (z ⁻¹' {(g v, k w)}) := by
    rw [href', EqRnDeriv_Count (μ := π.map z) (g v, k w),
      Measure.map_apply_of_aemeasurable hzm
        (measurableSet_singleton (g v, k w))]
  have hne : π ((x, y) ⁻¹' {(v, w)}) ≠ 0 := by
    simpa [Measure.prob, hmass_vw] using h
  by_contra h0
  rw [Measure.prob, hmass_gvkw] at h0
  exact hne (measure_mono_null hpre h0)


-- created on 2020-12-12
-- updated on 2026-12-12
