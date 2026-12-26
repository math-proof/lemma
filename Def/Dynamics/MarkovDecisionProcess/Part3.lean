module
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Def.Dynamics.MarkovRewardProcess.Part4
public import Def.Dynamics.MarkovDecisionProcess.Part2
public import Instance.IsMarkovKernel.Pi_kernel₁
open MeasureTheory ProbabilityTheory


public section

universe u v

/-!
# Markov decision processes

Ported from rl-theory-in-lean `RLTheory/MarkovDecisionProcess/MarkovDecisionProcess.lean`.

* `MDPSpec S A`: initial distribution `p₀`, transition law `P (s, a)`, reward `r` and discount `γ`.
* `MDPSpec.pi_kernel pi`, `MDPSpec.pi_kernel₁ pi`: a stationary policy `pi : S → ProbabilityMeasure A`
  as a Markov kernel `S → A`, resp. `(S × A) × S → A` (reading the last state).
* `MDPSpec.transition_kernel`: `P` as a Markov kernel `S × A → S`.
* `MDPSpec.induced_chain pi`: the Markov chain on state–action pairs induced by `pi`.
* `FiniteMDP S A`: an MDP on finite spaces with a policy whose induced chain is irreducible and
  aperiodic and `γ ∈ [0, 1)`; `FiniteMDP.MRP` is the induced `FiniteMRP (S × A)`.
-/


namespace MDPSpec

variable {S : Type u} {A : Type v} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [MeasurableSingletonClass S]

variable [Countable A] [MeasurableSingletonClass A] (M : MDPSpec S A)

-- the transition law as a Markov kernel S × A → S (rl: `MDPSpec.transition_kernel`)
@[expose] noncomputable def transition_kernel : Kernel (S × A) S :=
  Kernel.ofFunOfCountable fun sa => (M.P sa : Measure S)

end MDPSpec
