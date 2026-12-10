import Lemma.Random.MEqExpectS.of.CondIndep.Integrable.MeasurableJoint.Measurable
import Def.Probability.Process.HiddenMarkovSequence.Part2
import Initialize.Tactic.Attr.Basic
open MeasureTheory ProbabilityTheory Random


/--
Forgetting histories (corrected `Random.EqConditioned.of.Eq_Conditioned.independence_assumption.bidirectional.forget_histories`):
if, given the current step `(s t, a t)`, the future reward path `r[t:]` is conditionally independent of the
history `(r, s, a)[:t]`, then conditioning a function of `r[t:]` on the whole history up to step `t`
(`(r, s, a)[:t]` together with `(s t, a t)`) is the same, π-a.e., as conditioning on `(s t, a t)` alone.
The py lemma assumes only the plain independence `r t ⟂ (s[:t], a[:t])`, which does not suffice
(counterexample: fair bits `a 0, a 1` and `r 1 = a 0 xor a 1`).
Density-free: σ-algebra conditional expectations, via
`Random.MEqExpectS.of.CondIndep.Integrable.MeasurableJoint.Measurable`.
The hypothesis `h₃` follows from the one-step Markov property by `Random.CondIndepGetS_Slice.All_CondIndep_Get_Slice.All_Measurable`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {s : ℕ → Ω → S}
  {a : ℕ → Ω → A}
  {r : ℕ → Ω → ℝ}
  {t : ℕ}
  {g : (ℕ → ℝ) → ℝ}
-- given
  (h₀ : ∀ t, Measurable (r t, s t, a t))
  (h₁ : Measurable g)
  (h₂ : Integrable (g ∘ Expectation.asRV r[t:]) π)
  (h₃ : r[t:] ⟂ᵢ[π] (r, s, a)[:t] | (s t, a t)) :
-- imply
  𝔼[r: π](g r[t:] | (r, s, a)[:t], s t, a t) =ᵐ[π] 𝔼[r: π](g r[t:] | s t, a t) := by
-- proof
  have hFm : Measurable (Expectation.asRV r[t:]) :=
    Measurable.of_eval fun k ↦ (h₀ (t + k)).fst
  have hXm : Measurable ((r, s, a)[:t]) :=
    Measurable.of_eval fun i ↦ h₀ i
  have hZm : Measurable (s t, a t) := (h₀ t).snd
  apply MEqExpectS.of.CondIndep.Integrable.MeasurableJoint.Measurable
    (r := Expectation.asRV r[t:]) (a := (r, s, a)[:t]) (s := (s t, a t))
    h₁ (hFm.prodMk (hXm.prodMk hZm)) h₂ h₃


-- created on 2023-04-05
-- updated on 2026-11-17
