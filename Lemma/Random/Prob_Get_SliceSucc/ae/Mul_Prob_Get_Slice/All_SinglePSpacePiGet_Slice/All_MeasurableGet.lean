import Lemma.Random.Prob_Get_Slice.ae.Prod_Prob_CondGetS.All_SinglePSpacePiGet_Slice.All_MeasurableGet
open MeasureTheory ProbabilityTheory Random Fun
open scoped ProbabilityTheory


/--
One-step chain rule for a prefix density:

  \(\mathbb{P}_{\pi}(s[:n+1]) = \mathbb{P}_{\pi}(s[n] \mid s[:n]) \cdot \mathbb{P}_{\pi}(s[:n])\).
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure 𝒮]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {s : ℕ → Ω → 𝒮}
-- given
  (hs : ∀ k, Measurable s[k])
  (hP : ∀ n, SinglePSpace π (s[:n] : Ω → Fin n → 𝒮))
  (n : ℕ) :
-- imply
  have : ∀ k : ℕ, Measurable s[:k] :=
    All_MeasurableGetSlice.of.All_MeasurableGet hs
  have : SinglePSpace π (s[:n.succ] : Ω → Fin n.succ → 𝒮) := hP n.succ
  have : SinglePSpace π (s[:n] : Ω → Fin n → 𝒮) := hP n
  have : SinglePSpace π (s[n], fun ω => s[:n] ω) := All_SinglePSpacePiGet_Slice.All_SinglePSpacePiGet_Slice hP n
  ℙ[π](s[:n.succ]) =ᵐ[π] ℙ[π](s[n] | s[:n]) * ℙ[π](s[:n]) := by
-- proof
  intro _ _ _ _
  have hsucc :=
    Prob_Get_Slice.ae.Prod_Prob_CondGetS.All_SinglePSpacePiGet_Slice.All_MeasurableGet hs hP n.succ
  have hpref :=
    Prob_Get_Slice.ae.Prod_Prob_CondGetS.All_SinglePSpacePiGet_Slice.All_MeasurableGet hs hP n
  filter_upwards [hsucc, hpref] with ω h₁ h₂
  rw [h₁]
  simp only [Pi.mul_apply]
  rw [h₂, Finset.prod_apply, Finset.prod_apply, Nat.Iio_eq_range, Nat.Iio_eq_range,
    Finset.prod_range_succ, mul_comm]


-- created on 2026-11-19
-- updated on 2026-12-12
