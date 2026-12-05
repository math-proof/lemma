module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.MarkovPropertyChain.Part2
open MeasureTheory ProbabilityTheory


/--
[IsMarkovChain.markov_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/MarkovPropertyChain.lean)
-/
@[path]
private lemma main
  [MeasurableSpace S]
  {κ : Kernel S S} [IsMarkovKernel κ]
  {m : MeasurableSpace Ω}
  {X : ℕ → Ω → S}
  {ℱ : Filtration ℕ m}
  {μ : Measure Ω}
  {n : ℕ}
  {B : Set S}
-- given
  (hMC : IsMarkovChain X ℱ κ μ)
  (hB : MeasurableSet B) :
-- imply
  μ[(B.indicator (fun _ => (1 : ℝ))) ∘ X (n + 1) | ℱ n] =ᵐ[μ] fun ω => (κ (X n ω) B).toReal :=
-- proof
  hMC.markov_prop n B hB

/--
[measurable_shiftPath](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/MarkovPropertyChain.lean)
-/
@[path]
private lemma measurable_shiftPath_aux
  [MeasurableSpace S]
  {n : ℕ} :
-- imply
  Measurable (shiftPath n : (ℕ → S) → (ℕ → S)) := by
-- proof
  apply measurable_pi_lambda
  intro k
  exact measurable_pi_apply (n + k)

/--
[measurable_markovExpectation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/MarkovPropertyChain.lean)
-/
@[path]
private lemma measurable_markovExpectation_aux
  [MeasurableSpace S]
  [StandardBorelSpace S]
  [Nonempty S]
  {κ : Kernel S S} [IsMarkovKernel κ]
  {Y : (ℕ → S) → ℝ}
-- given
  (hY_meas : @Measurable _ _ MeasurableSpace.pi _ Y) :
-- imply
  Measurable (markovExpectation S κ Y) := by
-- proof
  let K := ProbabilityTheory.Kernel.traj (X := fun _ : ℕ => S) (markovLiftKernel κ) 0
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic 0) => S)
  have hfun : ∀ x : S, markovExpectation S κ Y x = ∫ ω, Y ω ∂(K (e.symm x)) := by
    intro x
    unfold markovExpectation MarkovChainPathMeasure ProbabilityTheory.Kernel.trajMeasure
    congr 1
    rw [Measure.map_dirac' (MeasurableEquiv.measurable _),
      Measure.dirac_bind (Kernel.measurable _)]
  simp_rw [show markovExpectation S κ Y = fun x => ∫ ω, Y ω ∂(K (e.symm x)) from
    funext hfun]
  exact (hY_meas.stronglyMeasurable.integral_kernel).measurable.comp e.symm.measurable

/--
[pathFiltration_le_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/MarkovPropertyChain.lean)
-/
@[path]
private lemma pathFiltration_le_pi_aux
  [MeasurableSpace S]
  {n : ℕ} :
-- imply
  pathFiltration S n ≤ MeasurableSpace.pi :=
-- proof
  (pathFiltration S).le' n


-- created on 2026-10-23
-- updated on 2026-12-05
