import Lemma.Random.Prob_JointGetS_Slice.eq.Prob.et.All_EqProb_JointGetS_SliceAdd_1MulProb_JointGetS_Slice_MulProbS_Cond.All_CondIndep_JointGetS_Slice.All_CondIndep_JointGetS_Slice.All_Measurable.All_Measurable
open MeasureTheory Random


/--
One-step factorization of the prefix probabilities of a Markov decision process: the probability of the prefix
extended by one step is the probability of the prefix times `ℙ(a[t] | s[t]) * ℙ(s[t+1] | s[t] ∧ a[t])`.
This is the right component of `Random.EqProbJoint.All_Eq_Mul_MulProbSCond…`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure S] [CountableMeasure A]
  [Countable S] [MeasurableSingletonClass S] [Countable A] [MeasurableSingletonClass A]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {s : ℕ → Ω → S} {a : ℕ → Ω → A} {«\sf{s}» : ℕ → S} {«\sf{a}» : ℕ → A}
-- given
  (hs : ∀ k, Measurable (s k))
  (ha : ∀ k, Measurable (a k))
  (hpol : ∀ t, ∀ _ : Measurable (s t),
    a t ⟂ᵢ[π] (s[:t], a[:t]) | s t)
  (htrans : ∀ t, ∀ _ : Measurable (s t, a t),
    s (t + 1) ⟂ᵢ[π] (s[:t], a[:t]) | (s t, a t)) :
-- imply
  have : ∀ i, SinglePSpace π (s i) := fun i =>
    SinglePSpace.of.Measurable (hs i)
  have : ∀ i j, SinglePSpace π (a i, s j) := fun i j =>
    SinglePSpace.of.Measurable.Measurable (ha i) (hs j)
  have : ∀ i, SinglePSpace π (s (i + 1), s i, a i) := fun i =>
    SinglePSpace.of.Measurable.Measurable (hs (i + 1)) ((hs i).prodMk (ha i))
  have : ∀ n, SinglePSpace π (s[:n + 1], a[:n]) := fun _ =>
    SinglePSpace.of.All_Measurable.All_Measurable hs ha
  ∀ t : ℕ, ℙ[π](s[:t + 1 + 1] = «\sf{s}»[:t + 1 + 1] ∧ a[:t + 1] = «\sf{a}»[:t + 1]) =
    ℙ[π](s[:t + 1] = «\sf{s}»[:t + 1] ∧ a[:t] = «\sf{a}»[:t]) *
      (ℙ[π]((a t) = «\sf{a}» t | (s t) = «\sf{s}» t) *
        ℙ[π]((s (t + 1)) = «\sf{s}» (t + 1) | (s t) = «\sf{s}» t ∧ (a t) = «\sf{a}» t)) := by
-- proof
  intro _ _ _ _
  exact (Prob_JointGetS_Slice.eq.Prob.et.All_EqProb_JointGetS_SliceAdd_1MulProb_JointGetS_Slice_MulProbS_Cond.All_CondIndep_JointGetS_Slice.All_CondIndep_JointGetS_Slice.All_Measurable.All_Measurable hs ha hpol htrans).2


-- created on 2026-10-04
-- updated on 2026-11-17
