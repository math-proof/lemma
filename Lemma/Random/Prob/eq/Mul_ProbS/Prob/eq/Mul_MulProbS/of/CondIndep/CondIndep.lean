import Lemma.Random.Eq_Mul_MulDivS.Eq_Mul.Eq_Mul.Subset
import Lemma.Random.Mul.CondIndep.Measurable.Measurable.Measurable
import Lemma.Random.Prob_Cond.eq.Div.of.SinglePSpace
import Instance.Probability.Process.DiscreteHMM.Part2
import Initialize.Tactic.Attr.Basic
open MeasureTheory Random IsDiscreteHMM


/-- `f[i]` on a bare function. Local: a public `GetElem` would clash with Mathlib `P[X]`. -/
@[reducible]
local instance : GetElem (α → β) α β (fun _ _ => True) where
  getElem f i _ := f i

lemma fun_getElem (f : α → β) (i : α) : f[i] = f i := rfl

/--
One-step factorization of the prefix probabilities of a hidden Markov sequence.
Let `x[i]` be the observations and `y[i]` the hidden labels (discrete, counting reference measures),
with, for every `t`, the emission independence `x[t + 1] ⟂ (x[:t + 1], y[:t + 1]) | y[t + 1]` and the
first-order Markov property `y[t + 1] ⟂ (x[:t + 1], y[:t]) | y[t]`.  Then for the fixed observed values
`«\sf{x}»` and any label sequence `«\sf{y}»`

  `ℙ(x[:1] = «\sf{x}»[:1], y[:1] = «\sf{y}»[:1]) = ℙ(x[0] = «\sf{x}»[0] | y[0] = «\sf{y}»[0]) * ℙ(y[0] = «\sf{y}»[0])`,
  `ℙ(x[:t+2] = «\sf{x}»[:t+2], y[:t+2] = «\sf{y}»[:t+2]) = ℙ(x[:t+1] = «\sf{x}»[:t+1], y[:t+1] = «\sf{y}»[:t+1])
      * (ℙ(y[t+1] = «\sf{y}»[t+1] | y[t] = «\sf{y}»[t]) * ℙ(x[t+1] = «\sf{x}»[t+1] | y[t+1] = «\sf{y}»[t+1]))`.

No non-vanishing assumption is needed: when a conditioning event is null, both sides vanish.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure Y] [CountableMeasure X]
  [Countable Y] [MeasurableSingletonClass Y] [Countable X] [MeasurableSingletonClass X]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : ℕ → Ω → X} {y : ℕ → Ω → Y} {«\sf{x}» : ℕ → X}
-- given
  (h : IsDiscreteHMM π x y)
  («\sf{y}» : ℕ → Y) :
-- imply
  have : ∀ i, SinglePSpace π (y i) := fun i => IsDiscreteHMM.singlePSpace_y (x := x) i
  have : ∀ i j, SinglePSpace π (y i, y j) := fun i j => IsDiscreteHMM.singlePSpace_yy (x := x) i j
  ℙ[π](x[:0 + 1] = «\sf{x}»[:0 + 1] ∧ y[:0 + 1] = «\sf{y}»[:0 + 1]) =
      ℙ[π](x[0] = «\sf{x}»[0] | y[0] = «\sf{y}»[0]) * ℙ[π](y[0] = «\sf{y}»[0]) ∧
    ∀ t : ℕ, ℙ[π](x[:t + 1 + 1] = «\sf{x}»[:t + 1 + 1] ∧ y[:t + 1 + 1] = «\sf{y}»[:t + 1 + 1]) =
      ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) *
        (ℙ[π](y[t + 1] = «\sf{y}»[t + 1] | y[t] = «\sf{y}»[t]) *
          ℙ[π](x[t + 1] = «\sf{x}»[t + 1] | y[t + 1] = «\sf{y}»[t + 1])) := by
-- proof
  intro hPy hPyy
  have hx := h.measurable_x
  have hy := h.measurable_y
  have h_emit := h.emit
  have h_markov := h.markov
  have : Nonempty X := ⟨«\sf{x}» 0⟩
  have : Nonempty Y := ⟨«\sf{y}» 0⟩
  have hP : ∀ a b : ℕ, (x[:(a : ℤ)], y[:(b : ℤ)]) ⁻¹' {(«\sf{x}»[:(a : ℤ)], «\sf{y}»[:(b : ℤ)])} =
      {ω | (∀ i < a, x i ω = «\sf{x}» i) ∧ ∀ i < b, y i ω = «\sf{y}» i} := by
    intro a b
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, JointRandomSymbol, Prod.mk.injEq, funext_iff]
    constructor
    ·
      intro h
      exact ⟨fun i hi => h.1 ⟨i, hi⟩, fun i hi => h.2 ⟨i, hi⟩⟩
    ·
      intro h
      exact ⟨fun i => h.1 i i.2, fun i => h.2 i i.2⟩
  have hJ : ∀ a b : ℕ, Measurable (x[:(a : ℤ)], y[:(b : ℤ)]) := fun a b =>
    (Measurable.of_eval fun i => hx _).prodMk (Measurable.of_eval fun i => hy _)
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → Set Ω, ∀ n, P n = {ω | (∀ i < n, x i ω = «\sf{x}» i) ∧ ∀ i < n, y i ω = «\sf{y}» i} :=
    ⟨_, fun _ => rfl⟩
  have hQ : ∀ n : ℕ, ℙ[π](x[:(n : ℤ)] = «\sf{x}»[:(n : ℤ)] ∧ y[:(n : ℤ)] = «\sf{y}»[:(n : ℤ)]) = π (P n) := by
    intro n
    rw [EqProb, hP, hPdef]
  have hprob : ∀ i, ℙ[π](y[i] = «\sf{y}»[i]) = π (y i ⁻¹' {«\sf{y}» i}) := fun i =>
    EqProb _
  have hcondx : ∀ i j, ℙ[π](x[i] = «\sf{x}»[i] | y[j] = «\sf{y}»[j]) =
      π (x i ⁻¹' {«\sf{x}» i} ∩ y j ⁻¹' {«\sf{y}» j}) / π (y j ⁻¹' {«\sf{y}» j}) := fun i j =>
    Prob_Cond.eq.Div.of.SinglePSpace inferInstance _ _
  have hcondy : ∀ i j, ℙ[π](y[i] = «\sf{y}»[i] | y[j] = «\sf{y}»[j]) =
      π (y i ⁻¹' {«\sf{y}» i} ∩ y j ⁻¹' {«\sf{y}» j}) / π (y j ⁻¹' {«\sf{y}» j}) := fun i j =>
    Prob_Cond.eq.Div.of.SinglePSpace (hPyy i j) _ _
  have key : ∀ (p : ℕ → Prop) (m : ℕ), (∀ i < m + 1, p i) ↔ (∀ i < m, p i) ∧ p m := fun p m =>
    ⟨fun h => ⟨fun i hi => h i (by omega), h m (by omega)⟩, fun h i hi => by
      obtain h' | rfl := Nat.lt_succ_iff_lt_or_eq.mp hi
      · exact h.1 i h'
      · exact h.2⟩
  refine ⟨?_, fun t => ?_⟩
  ·
    refine (hQ 1).trans ?_
    rw [hcondx 0 0, hprob 0]
    have e : P 1 = x 0 ⁻¹' {«\sf{x}» 0} ∩ y 0 ⁻¹' {«\sf{y}» 0} := by
      ext ω
      simp [hPdef]
    rw [e]
    if h0 : π (y 0 ⁻¹' {«\sf{y}» 0}) = 0 then
      have : π (x 0 ⁻¹' {«\sf{x}» 0} ∩ y 0 ⁻¹' {«\sf{y}» 0}) = 0 := measure_mono_null Set.inter_subset_right h0
      rw [this, h0]
      simp
    else
      rw [ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
  ·
    have hC : P (t + 1) ⊆ y t ⁻¹' {«\sf{y}» t} := by
      intro ω hω
      exact (hPdef _ ▸ hω).2 t (Nat.lt_succ_self t)
    have hset : P (t + 1 + 1) = P (t + 1) ∩ y (t + 1) ⁻¹' {«\sf{y}» (t + 1)} ∩ x (t + 1) ⁻¹' {«\sf{x}» (t + 1)} := by
      ext ω
      simp only [hPdef, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rw [key (fun i => x i ω = «\sf{x}» i), key (fun i => y i ω = «\sf{y}» i)]
      tauto
    have hJP : (x[:t + 1], y[:t + 1]) ⁻¹' {(«\sf{x}»[:t + 1], «\sf{y}»[:t + 1])} = P (t + 1) :=
      (hP (t + 1) (t + 1)).trans (hPdef _).symm
    have hJ₁ : Measurable (x[:t + 1], y[:t + 1]) := hJ (t + 1) (t + 1)
    have h₁ := Mul.CondIndep.Measurable.Measurable.Measurable (hx (t + 1)) hJ₁ (hy (t + 1))
      (h_emit t (hy (t + 1))) («\sf{x}» (t + 1)) («\sf{x}»[:t + 1], «\sf{y}»[:t + 1]) («\sf{y}» (t + 1))
    rw [hJP] at h₁
    have hJP₂ : (x[:t + 1], y[:t]) ⁻¹' {(«\sf{x}»[:t + 1], «\sf{y}»[:t])} =
        {ω | (∀ i < t + 1, x i ω = «\sf{x}» i) ∧ ∀ i < t, y i ω = «\sf{y}» i} := hP (t + 1) t
    have hJ₂ : Measurable (x[:t + 1], y[:t]) := hJ (t + 1) t
    have h₂ := Mul.CondIndep.Measurable.Measurable.Measurable (hy (t + 1)) hJ₂ (hy t)
      (h_markov t (hy t)) («\sf{y}» (t + 1)) («\sf{x}»[:t + 1], «\sf{y}»[:t]) («\sf{y}» t)
    have e₂ : {ω | (∀ i < t + 1, x i ω = «\sf{x}» i) ∧ ∀ i < t, y i ω = «\sf{y}» i} ∩ y t ⁻¹' {«\sf{y}» t} = P (t + 1) := by
      ext ω
      simp only [hPdef, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      rw [key (fun i => y i ω = «\sf{y}» i)]
      tauto
    have e₁ : y (t + 1) ⁻¹' {«\sf{y}» (t + 1)} ∩ {ω | (∀ i < t + 1, x i ω = «\sf{x}» i) ∧ ∀ i < t, y i ω = «\sf{y}» i} ∩ y t ⁻¹' {«\sf{y}» t} =
        y (t + 1) ⁻¹' {«\sf{y}» (t + 1)} ∩ P (t + 1) := by
      rw [Set.inter_assoc, e₂]
    rw [hJP₂, e₁, e₂] at h₂
    have h := Eq_Mul_MulDivS.Eq_Mul.Eq_Mul.Subset hC h₁ h₂
    rw [show ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) = π (P (t + 1)) from hQ (t + 1)]
    refine (hQ (t + 1 + 1)).trans ?_
    rwa [hcondy (t + 1) t, hcondx (t + 1) (t + 1), hset]


-- created on 2026-10-02
-- updated on 2026-12-12