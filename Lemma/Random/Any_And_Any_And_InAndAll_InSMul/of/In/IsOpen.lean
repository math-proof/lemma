module
public import Lemma.Random.Any_AndLt0_All_FunctionAll_LtArgsIndentedDistToNNReal_ToNNRealLintegral_Fun.In.IsOpen
public import Lemma.Random.Any_AndMeasurable_Any_AndIsOpen_And_All_Function_All_DistToNNReal_LtToNNRealIntegral.Lt0
public import Lemma.Random.IsProbabilityMeasureSMulInv_Sum_Dirac.Lt0
open Classical MeasureTheory Random
open scoped ENNReal


/--
An open set of the weak topology contains the empirical measures whose cell masses lie in a small
open set of frequencies. The cells come from one finite measurable map, the reference probability
itself has cell masses in that open set, and the containment holds for every positive sample size.
-/
@[path]
private lemma main
  {α : Type u} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
  {U : Set (ProbabilityMeasure α)} {ν : ProbabilityMeasure α}
-- given
  (hU : IsOpen U)
  (hν : ν ∈ U) :
-- imply
  ∃ β : Type u, ∃ _ : Fintype β, ∃ _ : MeasurableSpace β, ∃ _ : MeasurableSingletonClass β,
    ∃ φ : α → β, Measurable φ ∧
    ∃ V : Set (β → ℝ), IsOpen V ∧
      (fun a => ((ν : Measure α).map φ {a}).toReal) ∈ V ∧
      ∀ {n : ℕ} (hn : n > 0) (ω : Fin n → α),
        (fun a => ((((n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (ω ⟨i.1, i.2⟩)).map φ) {a}).toReal) ∈ V →
        (⟨(n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (ω ⟨i.1, i.2⟩),
          IsProbabilityMeasureSMulInv_Sum_Dirac.Lt0 hn⟩ : ProbabilityMeasure α) ∈ U := by
-- proof
  obtain ⟨s, ε, hε, hball⟩ := Any_AndLt0_All_FunctionAll_LtArgsIndentedDistToNNReal_ToNNRealLintegral_Fun.In.IsOpen hU hν
  obtain ⟨N, φ, hφ, V, hVopen, hνV, hfiber⟩ :=
    Any_AndMeasurable_Any_AndIsOpen_And_All_Function_All_DistToNNReal_LtToNNRealIntegral.Lt0 (ν := ν) (s := s) hε
  refine ⟨↥s → Fin (N + 1), inferInstance, inferInstance, inferInstance, φ, hφ, V, hVopen, hνV, ?_⟩
  intro n hn ω hmass
  let ρ : ProbabilityMeasure α :=
    ⟨(n : ENNReal)⁻¹ • ∑ i : Fin n, Measure.dirac (ω ⟨i.1, i.2⟩), IsProbabilityMeasureSMulInv_Sum_Dirac.Lt0 hn⟩
  apply hball ρ
  apply hfiber ρ
  simpa [ρ] using hmass


-- created on 2026-11-02
-- updated on 2026-12-09
