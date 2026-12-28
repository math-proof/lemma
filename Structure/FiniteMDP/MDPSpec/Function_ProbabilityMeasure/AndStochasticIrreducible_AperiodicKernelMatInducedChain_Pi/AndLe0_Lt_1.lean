module
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Def.Dynamics.MarkovRewardProcess.Part4
public import Def.Dynamics.MarkovDecisionProcess.Part4
@[expose] public section
open MeasureTheory ProbabilityTheory


universe u v
structure FiniteMDP (S : Type u) (A : Type v) [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] extends MDPSpec S A where
  pi : S → ProbabilityMeasure A
  hM : StochasticIrreducible ((MDPSpec.mk p₀ P r γ).induced_chain pi).kernel_mat ∧
    Aperiodic ((MDPSpec.mk p₀ P r γ).induced_chain pi).kernel_mat
  hγ : 0 ≤ γ ∧ γ < 1
