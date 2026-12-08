import Lemma.Random.Prob_Cond.eq.Div.of.SinglePSpace
import Lemma.Random.SinglePSpace.SinglePSpace.of.SinglePSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Conditional
import Def.Probability.Process.HiddenMarkovSequence.Part2
import Instance.Probability.SinglePSpaceMeasurable
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Nat.FunctionNat
open MeasureTheory ProbabilityTheory Measure Random Fun
open scoped ProbabilityTheory


/--
Let \(X\) be a candidate label variable and \(Y=(Y_0,\ldots,Y_{m-1})\)
the feature vector. Assume each \(Y_t\), for \(0<t<m\), is independent
of \((Y_0,\ldots,Y_{t-1})\) conditional on \(X\). For a label value \(a\)
and an observed feature vector \(b\), the naïve Bayes factorization is

\[
\mathbb P_\pi(X=a\mid Y=b)
=
\frac{\mathbb P_\pi(X=a)\displaystyle\prod_{j=0}^{m-1}
       \mathbb P_\pi(Y_j=b_j\mid X=a)}
     {\mathbb P_\pi(Y=b)}.
\]

When \(\mathbb P_\pi(X=a)=0\), the joint event \(X=a\land Y=b\) is also
null, and both sides are zero. The
[discrete conditional probability quotient](?lemma=Random.Prob_Cond.eq.Div.of.SinglePSpace)
uses extended nonnegative real division, with \(0/0=0\), so the identity
also covers zero-probability evidence.

For document classification, \(Y\) can encode word-presence features and
\(X\) a semantic tag. With the observed vector fixed, the same evidence
denominator is used for every tag.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure α] [CountableMeasure β]
  [Countable α] [Countable β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : Ω → α} [Fact (Measurable x)]
  {y : ℕ → Ω → β} {m : ℕ} [Fact (Measurable y[:m])]
  {«\sf{x}» : α} {«\sf{y}» : ℕ → β}
-- given
  (h₀ : ∀ t : ℕ, t > 0 → t < m → y[t] ⟂ᵢ[x, ‹Fact (Measurable x)›.out; π] y[:t]) :
-- imply
  have : SinglePSpace π x :=
    SinglePSpace.of.SinglePSpace.fst
      (inferInstance : SinglePSpace π (x, show Ω → Fin m → β from y[:m]))
  have : SinglePSpace π y[:m] :=
    SinglePSpace.of.Measurable ‹Fact (Measurable y[:m])›.out
  have : ∀ j : Fin m, SinglePSpace π (y[j], x) :=
    fun j => SinglePSpace.of.Measurable.Measurable ((measurable_pi_apply j).comp ‹Fact (Measurable y[:m])›.out) ‹Fact (Measurable x)›.out
  ℙ[π](x = «\sf{x}» | y[:m] = «\sf{y}»[:m]) =
    ℙ[π](x = «\sf{x}») *
      (∏ j : Fin m, ℙ[π](y[j] = «\sf{y}»[j] | x = «\sf{x}»)) /
      ℙ[π](y[:m] = «\sf{y}»[:m]) := by
-- proof
  intro hxs hys hyx
  by_cases hp : ℙ[π](x = «\sf{x}») = 0 <;> dsimp only
  ·
    have hmeasure : π (x ⁻¹' {«\sf{x}»}) = 0 :=
      (EqProb (x := x) _).symm.trans hp
    have hjoint := measure_mono_null
      (Set.inter_subset_left (t := (show Ω → Fin m → β from y[:m]) ⁻¹' {«\sf{y}»[:m]}))
      hmeasure
    rw [Prob_Cond.eq.Div.of.SinglePSpace inferInstance, hjoint, hp,
      zero_mul, ENNReal.zero_div, ENNReal.zero_div]
  let a : α := «\sf{x}»
  let b : ℕ → β := «\sf{y}»
  let ys : Ω → Fin m → β := y[:m]
  let A : Set Ω := x ⁻¹' {a}
  let prefixSet : ℕ → Set Ω := fun k => ⋂ j : Fin k, y[j] ⁻¹' {b j}
  have hA : MeasurableSet A := ‹Fact (Measurable x)›.out (measurableSet_singleton a)
  have hAtop : π A ≠ ⊤ := measure_ne_top π A
  have hyj : ∀ j : Fin m, Measurable y[j] :=
    fun j => (measurable_pi_apply j).comp ‹Fact (Measurable y[:m])›.out
  have hslice_meas (k : ℕ) (hk : k ≤ m) : Measurable (show Ω → Fin k → β from y[:k]) := by
    apply Measurable.of_eval
    intro i
    have : (fun ω => y[:k] ω i) = fun ω => y[:m] ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
      funext ω
      rfl
    rw [this]
    exact (measurable_pi_apply _).comp ‹Fact (Measurable y[:m])›.out
  have hslice_apply {k : ℕ} {ω : Ω} {j : Fin k} :
    y[:k] ω j = (y (j + 0)) ω := by
    rfl
  have hb_apply {k : ℕ} {j : Fin k} : b[:k] j = b (j + 0) := by
    unfold Function.getSlice
    dsimp only [FunSlice.slice]
    rfl
  have hslice_set (k : ℕ) :
    (show Ω → Fin k → β from y[:k]) ⁻¹' {b[:k]} = prefixSet k := by
    ext ω
    simp only [prefixSet, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
    constructor
    ·
      intro h j
      have hij := congrFun h j
      rw [hslice_apply, hb_apply] at hij
      simpa using hij
    ·
      intro h
      funext j
      rw [hslice_apply, hb_apply]
      simpa using h j
  have hinter (k : ℕ) : prefixSet (k + 1) = prefixSet k ∩ y k ⁻¹' {b k} := by
    ext ω
    simp only [prefixSet, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    ·
      intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last k)⟩
    ·
      intro h j
      refine Fin.lastCases ?_ (fun i => ?_) j
      ·
        exact h.2
      ·
        exact h.1 i
  have hA0 : π A ≠ 0 := by
    simpa only [A, a, ← EqProb (x := x)] using hp
  have hratio : ∀ k, k ≤ m →
    π (A ∩ prefixSet k) / π A =
      ∏ j : Fin k, π (A ∩ y[j] ⁻¹' {b j}) / π A := by
    intro k hk
    induction k with
    | zero =>
      have h0 : prefixSet 0 = Set.univ := by
        ext ω
        simp [prefixSet]
      simp [h0, Set.inter_univ, ENNReal.div_self hA0 hAtop]
    | succ k ih =>
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      have ih := ih hk'
      have hL : π (A ∩ prefixSet (k + 1)) * π A =
        π (A ∩ y k ⁻¹' {b k}) * π (A ∩ prefixSet k) := by
        if hk0 : k = 0 then
          subst hk0
          have hU : prefixSet 0 = Set.univ := by
            ext ω
            simp [prefixSet]
          rw [hinter 0, hU, Set.univ_inter, Set.inter_univ]
        else
          have ht0 : k > 0 := Nat.pos_of_ne_zero hk0
          have htm : k < m := Nat.lt_of_succ_le hk
          have hm' := ‹Fact (Measurable x)›.out.comap_le
          let S : Set Ω := y k ⁻¹' {b k}
          let T : Set Ω := (show Ω → Fin k → β from y[:k]) ⁻¹' {b[:k]}
          have hyk : Measurable (y k) := hyj ⟨k, htm⟩
          have hS : MeasurableSet S := hyk (measurableSet_singleton _)
          have hT : MeasurableSet T := (hslice_meas k (Nat.le_of_lt htm)) (measurableSet_singleton _)
          have hST : MeasurableSet (S ∩ T) := hS.inter hT
          have hAm : MeasurableSet[MeasurableSpace.comap x inferInstance] A :=
            ⟨{a}, measurableSet_singleton a, rfl⟩
          have hci :=
            ((condIndepFun_iff_condExp_inter_preimage_eq_mul hyk (hslice_meas k (Nat.le_of_lt htm))).1
              (h₀ k ht0 htm)) {b k} {show Fin k → β from b[:k]}
              (measurableSet_singleton _) (measurableSet_singleton _)
          have hint (U : Set Ω) (hU : MeasurableSet U) :
            Integrable (U.indicator fun _ : Ω => (1 : ℝ)) π :=
            (integrable_const _).indicator hU
          have hmass (U : Set Ω) (hU : MeasurableSet U) :
            ∫ ω in A, (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω ∂π =
              (π (A ∩ U)).toReal := by
            rw [setIntegral_condExp hm' (hint U hU) hAm, ← integral_indicator hA,
              Set.indicator_indicator, integral_indicator (hA.inter hU), setIntegral_const,
              Measure.real_def, smul_eq_mul, mul_one]
          have hAne : A.Nonempty := by
            apply Set.nonempty_iff_ne_empty.2
            intro hempty
            apply hA0
            simp [hempty]
          let ω0 : Ω := hAne.some
          have hω0 : ω0 ∈ A := hAne.some_mem
          have hconst (U : Set Ω) (hU : MeasurableSet U) :
            ∀ ω ∈ A, (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω =
              (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω0 := by
            intro ω hω
            apply stronglyMeasurable_condExp.factorsThrough
            have hxω : x ω = a := by simpa [A] using hω
            have hx0 : x ω0 = a := by simpa [A] using hω0
            rw [hxω, hx0]
          have hscale (U : Set Ω) (hU : MeasurableSet U) :
            (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω0 * (π A).toReal =
              (π (A ∩ U)).toReal := by
            have hfun : ∫ ω in A, (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω ∂π =
              (π⟦U | MeasurableSpace.comap x inferInstance⟧) ω0 * (π A).toReal := by
              rw [setIntegral_congr_fun hA (fun ω hω => hconst U hU ω hω),
                setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
            rw [← hfun, hmass U hU]
          have hprod_int : ∫ ω in A, (π⟦S ∩ T | MeasurableSpace.comap x inferInstance⟧) ω ∂π =
            (π (A ∩ S)).toReal * (π (A ∩ T)).toReal / (π A).toReal := by
            have hcongr : ∫ ω in A, (π⟦S ∩ T | MeasurableSpace.comap x inferInstance⟧) ω ∂π =
              ∫ ω in A, (π⟦S | MeasurableSpace.comap x inferInstance⟧) ω *
                (π⟦T | MeasurableSpace.comap x inferInstance⟧) ω ∂π :=
              setIntegral_congr_ae (hm' A hAm) (hci.mono fun ω hω _ => hω)
            rw [hcongr]
            have hpt : ∀ ω ∈ A,
              (π⟦S | MeasurableSpace.comap x inferInstance⟧) ω *
                (π⟦T | MeasurableSpace.comap x inferInstance⟧) ω =
                (π⟦S | MeasurableSpace.comap x inferInstance⟧) ω0 *
                  (π⟦T | MeasurableSpace.comap x inferInstance⟧) ω0 := by
              intro ω hω
              rw [hconst S hS ω hω, hconst T hT ω hω]
            rw [setIntegral_congr_fun hA hpt, setIntegral_const, Measure.real_def,
              smul_eq_mul]
            have hs := hscale S hS
            have ht := hscale T hT
            have hp : (π A).toReal ≠ 0 := (ENNReal.toReal_pos hA0 hAtop).ne'
            rw [eq_div_iff hp]
            calc
              _ = (π⟦S | MeasurableSpace.comap x inferInstance⟧) ω0 * (π A).toReal *
                  ((π⟦T | MeasurableSpace.comap x inferInstance⟧) ω0 * (π A).toReal) := by
                ring
              _ = (π (A ∩ S)).toReal * (π (A ∩ T)).toReal := by
                rw [hs, ht]
          have hmassST : ∫ ω in A, (π⟦S ∩ T | MeasurableSpace.comap x inferInstance⟧) ω ∂π =
            (π (A ∩ (S ∩ T))).toReal := by
            simpa [Set.inter_assoc, Set.inter_comm A (S ∩ T), Set.inter_left_comm A S T] using
              hmass (S ∩ T) hST
          have hneL : π (A ∩ (S ∩ T)) ≠ ⊤ := measure_ne_top _ _
          have hneR : π (A ∩ S) * π (A ∩ T) / π A ≠ ⊤ :=
            ENNReal.div_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) hA0
          have hreal : (π (A ∩ (S ∩ T))).toReal =
            (π (A ∩ S) * π (A ∩ T) / π A).toReal := by
            rw [ENNReal.toReal_div, ENNReal.toReal_mul, ← hmassST, hprod_int]
          have heq : π (A ∩ (S ∩ T)) = π (A ∩ S) * π (A ∩ T) / π A :=
            (ENNReal.toReal_eq_toReal_iff' hneL hneR).mp hreal
          have hsets : A ∩ prefixSet (k + 1) = A ∩ (S ∩ T) := by
            dsimp only [S, T]
            rw [hinter k, hslice_set k]
            ac_rfl
          have hSset : A ∩ S = A ∩ y k ⁻¹' {b k} := by
            dsimp only [S]
          have hTset : A ∩ T = A ∩ prefixSet k := by
            dsimp only [T]
            rw [hslice_set k]
          rw [hsets, heq, mul_comm, ENNReal.mul_div_cancel hA0 hAtop, hSset, hTset]
      have hdiv : π (A ∩ prefixSet (k + 1)) / π A =
        π (A ∩ y k ⁻¹' {b k}) / π A * (π (A ∩ prefixSet k) / π A) := by
        apply (ENNReal.toReal_eq_toReal_iff'
          (ENNReal.div_ne_top (measure_ne_top _ _) hA0)
          (ENNReal.mul_ne_top
            (ENNReal.div_ne_top (measure_ne_top _ _) hA0)
            (ENNReal.div_ne_top (measure_ne_top _ _) hA0))).mp
        rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
        have hreal : (π (A ∩ prefixSet (k + 1))).toReal * (π A).toReal =
          (π (A ∩ y k ⁻¹' {b k})).toReal * (π (A ∩ prefixSet k)).toReal := by
          rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, hL]
        field_simp [(ENNReal.toReal_pos hA0 hAtop).ne']
        linear_combination hreal
      rw [Fin.prod_univ_castSucc, hdiv, ih, mul_comm]
      simp [Fin.val_last]
  have hC : ys ⁻¹' {b[:m]} = prefixSet m := hslice_set m
  have hmarg : ℙ[π](x = a) = π A := by
    simpa [a, A] using EqProb (x := x) a
  have hmargY : ℙ[π](ys = b[:m]) = π (ys ⁻¹' {b[:m]}) :=
    EqProb (x := ys) b[:m]
  have hcond : ℙ[π](x = a | ys = b[:m]) =
    π (A ∩ ys ⁻¹' {b[:m]}) / π (ys ⁻¹' {b[:m]}) := by
    have h :
      ℙ[π](x = a | y[:m] = (show Fin m → β from b[:m])) =
        π (x ⁻¹' {a} ∩ (show Ω → Fin m → β from y[:m]) ⁻¹' {show Fin m → β from b[:m]}) /
          π ((show Ω → Fin m → β from y[:m]) ⁻¹' {show Fin m → β from b[:m]}) :=
      Prob_Cond.eq.Div.of.SinglePSpace inferInstance a (show Fin m → β from b[:m])
    simpa [a, A, ys, Set.inter_comm] using h
  have hfac : ∀ j : Fin m, ℙ[π](y[j] = b j | x = a) =
    π (A ∩ y[j] ⁻¹' {b j}) / π A := by
    intro j
    have h :
      ℙ[π](y[j] = b j | x = a) =
        π (y[j] ⁻¹' {b j} ∩ x ⁻¹' {a}) / π (x ⁻¹' {a}) :=
      Prob_Cond.eq.Div.of.SinglePSpace inferInstance (b j) a
    simpa [a, A, Set.inter_comm] using h
  have hprod : ∏ j : Fin m, ℙ[π](y[j] = b j | x = a) =
    π (A ∩ prefixSet m) / π A := by
    rw [Finset.prod_congr rfl (fun j _ => hfac j)]
    exact (hratio m le_rfl).symm
  calc
    _ = ℙ[π](x = a | ys = b[:m]) := rfl
    _ = π (A ∩ ys ⁻¹' {b[:m]}) / π (ys ⁻¹' {b[:m]}) := hcond
    _ = π A * (π (A ∩ ys ⁻¹' {b[:m]}) / π A) / π (ys ⁻¹' {b[:m]}) := by
      rw [ENNReal.mul_div_cancel hA0 hAtop]
    _ = ℙ[π](x = a) * (∏ j : Fin m, ℙ[π](y[j] = b j | x = a)) /
        ℙ[π](ys = b[:m]) := by
      rw [hC, ← hprod]
      rw [← hmarg, ← hC, ← hmargY]
    _ = ℙ[π](x = «\sf{x}») *
        (∏ j : Fin m, ℙ[π](y[j] = «\sf{y}»[j] | x = «\sf{x}»)) /
        ℙ[π](y[:m] = «\sf{y}»[:m]) := rfl


-- created on 2024-06-18
-- updated on 2026-11-23
