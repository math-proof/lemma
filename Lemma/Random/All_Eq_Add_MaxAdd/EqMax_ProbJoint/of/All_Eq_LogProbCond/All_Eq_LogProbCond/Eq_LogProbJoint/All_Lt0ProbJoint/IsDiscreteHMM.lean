import Lemma.Random.IsHiddenMarkovPr.of.CondIndep.CondIndep
import Syntax.Order.Max
import Def.Function.Type
import Def.Algebra.BigOperators.Reduced
import Instance.Algebra.BigOperators.Reduced.Part3
import Instance.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Matrix.Basic
import Lemma.Fin.IteSnoc.eq.Ite.of.Le
import Lemma.Fin.Snoc_Last.eq.Last
import Lemma.Finset.SupUniv.eq.SupUnivSupUnivSnoc
import Lemma.Finset.SupAdd.eq.AddSup
import Lemma.Random.All_Imp_Eq.of.IsHiddenMarkovFac
import Lemma.Random.IsHiddenMarkovFac.of.All_Eq.IsHiddenMarkovPr
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Nat.FunctionNat
open Fin Finset MeasureTheory Measure Random IsDiscreteHMM Fun
open scoped ENNReal.ToRealCoe
set_option maxHeartbeats 800000


@[path]
private lemma main
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure Y] [CountableMeasure X]
  [Countable Y] [MeasurableSingletonClass Y] [Countable X] [MeasurableSingletonClass X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [NeZero (n : ℕ)]
  {π : Measure Ω} [IsProbabilityMeasure π]
  {x : ℕ → Ω → X} {y : ℕ → Ω → Y} {«\sf{x}» : ℕ → X}
  {s : ℕ → (ℕ → Y) → ℝ}
  {e : ℕ → Y → ℝ}
  {G : Y → Y → ℝ}
-- given
  (h₀ : IsDiscreteHMM π (x) (y))
  (hPy : ∀ i, SinglePSpace π ((y) i) := fun i => IsDiscreteHMM.singlePSpace_y (x := x) i)
  (hPyy : ∀ i j, SinglePSpace π ((y) i, (y) j) :=
    fun i j => IsDiscreteHMM.singlePSpace_yy (x := x) i j)
  (h₁ : ∀ t («\sf{y}» : ℕ → Y), (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) : ℝ) > 0)
  (h₂ : ∀ t («\sf{y}» : ℕ → Y), s t «\sf{y}» = (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) : ℝ).log)
  (h₃ : ∀ t («\sf{y}» : ℕ → Y), e t («\sf{y}» (t)) = (ℙ[π]((x (t)) = («\sf{x}» (t)) | (y (t)) = («\sf{y}» (t))) : ℝ).log)
  (h₄ : ∀ i («\sf{y}» : ℕ → Y),
    G ((«\sf{y}» (i + 1))) ((«\sf{y}» (i))) = (ℙ[π]((y (i + 1)) = («\sf{y}» (i + 1)) | (y (i)) = («\sf{y}» (i))) : ℝ).log) :
-- imply
  let x' : ℕ → Y → ℝ :=
    fun t a => max[«\sf{y}» : Fin t → Y] s t (fun i => if h : i < t then «\sf{y}» ⟨i, h⟩ else a);
  (∀ t, x'[t + 1] = e (t + 1) + Function.max (Matrix.transpose (G + x'[t]))) ∧
    max[«\sf{y}» : Fin n → Y] (ℙ[π](x[:n] = «\sf{x}»[:n] ∧ y[:n] = «\sf{y}») : ℝ) =
      x'[n - 1].max.exp := by
-- proof
  intro x'
  have h₅ : ∀ (t : ℕ) (a : Y), x'[t] a = max[«\sf{y}» : Fin t → Y] s t (fun i => if h : i < t then «\sf{y}» ⟨i, h⟩ else a) :=
    fun _ _ => rfl
  have hX : (ReferenceMeasure.measure : Measure X) = Measure.count := CountableMeasure.measure_eq_count
  have hY : (ReferenceMeasure.measure : Measure Y) = Measure.count := CountableMeasure.measure_eq_count
  have := hPy
  have := hPyy
  have : ∀ k : ℕ, SinglePSpace π ((x)[:k], (y)[:k]) := fun k => inferInstance
  have hQ : ∀ (ys : ℕ → Y) (k : ℕ), (ℙ[π](x[:(k : ℤ)] = «\sf{x}»[:(k : ℤ)] ∧ y[:(k : ℤ)] = ys[:(k : ℤ)]) : ENNReal) =
      π {ω | (∀ i < k, (x (i)) ω = («\sf{x}» (i))) ∧ ∀ i < k, (y (i)) ω = ys i} := by
    intro ys k
    rw [EqProb]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, JointRandomSymbol, Prod.mk.injEq, funext_iff]
    constructor
    ·
      intro h
      exact ⟨fun i hi => h.1 ⟨i, hi⟩, fun i hi => h.2 ⟨i, hi⟩⟩
    ·
      intro h
      exact ⟨fun i => h.1 i i.2, fun i => h.2 i i.2⟩
  have hM : ∀ (t : ℕ) (ys : ℕ → Y), π {ω | (∀ i < t + 1, (x (i)) ω = («\sf{x}» (i))) ∧ ∀ i < t + 1, (y (i)) ω = ys i} ≠ 0 := fun t ys h0 => by
    apply (h₁ t ys).ne'
    have h' := hQ ys (t + 1)
    push_cast at h'
    rw [h'.trans h0]
    rfl
  have hE : ∀ (t : ℕ) (a : Y), (0 : ℝ) < (ℙ[π]((x (t)) = («\sf{x}» (t)) | (y (t)) = a) : ℝ) := by
    intro t a
    have hdiv := Prob_Cond.eq.Div.of.SinglePSpace inferInstance (π := π) (x := (x (t))) (y := (y (t)))
      («\sf{x}» (t)) a
    show 0 < ((ℙ[π]((x (t)) = («\sf{x}» (t)) | (y (t)) = a) : ENNReal)).toReal
    rw [hdiv]
    have hsub : {ω | (∀ i < t + 1, (x (i)) ω = («\sf{x}» (i))) ∧ ∀ i < t + 1, (y (i)) ω = (fun _ => a) i} ⊆ (x (t)) ⁻¹' {(«\sf{x}» (t))} ∩ (y (t)) ⁻¹' {a} :=
      fun ω h => ⟨h.1 t (by omega), h.2 t (by omega)⟩
    have hne : π ((x (t)) ⁻¹' {(«\sf{x}» (t))} ∩ (y (t)) ⁻¹' {a}) ≠ 0 := fun h0 => hM t (fun _ => a) (measure_mono_null hsub h0)
    exact ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hne, measure_ne_top _ _⟩).ne'
      (ENNReal.div_lt_top (measure_ne_top _ _) (fun h0 => hne (measure_mono_null Set.inter_subset_right h0))).ne
  have hT : ∀ (i : ℕ) (a b : Y), (0 : ℝ) < (ℙ[π]((y (i + 1)) = a | (y (i)) = b) : ℝ) := by
    intro i a b
    have hdiv := Prob_Cond.eq.Div.of.SinglePSpace inferInstance (π := π) (x := (y (i + 1))) (y := (y (i))) a b
    show 0 < ((ℙ[π]((y (i + 1)) = a | (y (i)) = b) : ENNReal)).toReal
    rw [hdiv]
    have hsub : {ω | (∀ k < i + 1 + 1, (x (k)) ω = («\sf{x}» (k))) ∧ ∀ k < i + 1 + 1, (y (k)) ω = (fun k => if k = i + 1 then a else b) k} ⊆ (y (i + 1)) ⁻¹' {a} ∩ (y (i)) ⁻¹' {b} :=
      fun ω h => ⟨by simpa using h.2 (i + 1) (by omega), by simpa using h.2 i (by omega)⟩
    have hne : π ((y (i + 1)) ⁻¹' {a} ∩ (y (i)) ⁻¹' {b}) ≠ 0 := fun h0 => hM (i + 1) (fun k => if k = i + 1 then a else b) (measure_mono_null hsub h0)
    exact ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hne, measure_ne_top _ _⟩).ne'
      (ENNReal.div_lt_top (measure_ne_top _ _) (fun h0 => hne (measure_mono_null Set.inter_subset_right h0))).ne
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → (ℕ → Y) → ℝ, ∀ t (ys : ℕ → Y), P t ys = (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = ys[:t + 1]) : ℝ) := ⟨fun t ys => (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = ys[:t + 1]) : ℝ), fun _ _ => rfl⟩
  have h₁ : ∀ t (ys : ℕ → Y), P t ys > 0 := fun t ys => by rw [hPdef]; exact h₁ t ys
  have h₀ : IsHiddenMarkovFac π (x) (y) («\sf{x}») P := IsHiddenMarkovFac.of.All_Eq.IsHiddenMarkovPr (IsHiddenMarkovPr.of.CondIndep.CondIndep h₀) hPdef
  have h₂ : ∀ t (ys : ℕ → Y), s t ys = (P t ys).log := fun t ys => by rw [h₂, hPdef]
  have hpre := All_Imp_Eq.of.IsHiddenMarkovFac h₀
  have he : ∀ (t : ℕ) (a : Y),
      e t a = (ℙ[π]((x t) = («\sf{x}» t) | (y t) = a) : ℝ).log :=
    fun t a => h₃ t (fun _ => a)
  have hG : ∀ (i : ℕ) (a b : Y), G a b = (ℙ[π]((y (i + 1)) = a | (y (i)) = b) : ℝ).log := fun i a b => by
    simpa using h₄ i (fun k => if k = i + 1 then a else b)
  have hTt := hT
  have hGt := hG
  have hstep : ∀ t a b (ys0 : Fin t → Y),
      s (t + 1) (fun i => if h : i < t + 1 then Fin.snoc (α := fun _ => Y) ys0 b ⟨i, h⟩ else a) =
        s t (fun i => if h : i < t then ys0 ⟨i, h⟩ else b) + G a b + e (t + 1) a := by
    intro t a b ys0
    rw [h₂, h₂, (h₀ _).2 t, hpre t _ _ fun i hi => IteSnoc.eq.Ite.of.Le hi ys0 b a]
    rw [dite_eq_right (lt_irrefl (t + 1)), dite_eq_left (Nat.lt_succ_self t), Snoc_Last.eq.Last,
      Real.log_mul (h₁ _ _).ne' (mul_pos (hTt t a b) (hE _ a)).ne', Real.log_mul (hTt t a b).ne' (hE _ a).ne', hGt t a b, he]
    ring
  refine ⟨fun t => ?_, ?_⟩
  ·
    funext a
    change x'[t + 1] a = e (t + 1) a +
      (Function.max fun b : Y => fun c : Y => G c b + x'[t] b) a
    rw [Function.max, Finset.sup'_apply]
    rw [h₅, SupUniv.eq.SupUnivSupUnivSnoc]
    simp only [hstep, SupAdd.eq.AddSup]
    rw [add_comm]
    congr 1
    refine Finset.sup'_congr _ rfl fun b _ => ?_
    show _ = G a b + x'[t] b
    rw [h₅, add_comm]
  ·
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
    simp only [Nat.add_sub_cancel]
    have pad : ∀ (k : ℕ) (c : Y) (w : Fin k → Y), ((fun i : ℕ => if h : i < k then w ⟨i, h⟩ else c)[:k] : Fin k → Y) = w := by
      intro k c w
      funext i
      show (if h : i.val + 0 < k then w ⟨i.val + 0, h⟩ else c) = w i
      simp
    have e : ∀ «\sf{y}» : Fin (m + 1) → Y, (ℙ[π](x[:(m + 1 : ℕ)] = «\sf{x}»[:(m + 1 : ℕ)] ∧ y[:(m + 1 : ℕ)] = «\sf{y}») : ℝ) = P (m + 1 - 1) (fun i => if h : i < m + 1 then «\sf{y}» ⟨i, h⟩ else Classical.arbitrary Y) := by
      intro «\sf{y}»
      rw [Nat.add_sub_cancel, hPdef]
      exact congrArg (fun w => (ℙ[π](x[:(m + 1 : ℕ)] = «\sf{x}»[:(m + 1 : ℕ)] ∧ y[:(m + 1 : ℕ)] = w) : ℝ)) (pad (m + 1) (Classical.arbitrary Y) «\sf{y}»).symm
    simp only [e, Nat.add_sub_cancel]
    rw [SupUniv.eq.SupUnivSupUnivSnoc, Function.max,
      Finset.apply_sup'_eq_sup'_comp _ Real.exp (fun u v => Real.exp_monotone.map_sup u v)]
    refine Finset.sup'_congr _ rfl fun b _ => ?_
    rw [Function.comp_apply]
    show _ = Real.exp (x'[m] b)
    rw [h₅, Finset.apply_sup'_eq_sup'_comp _ Real.exp (fun u v => Real.exp_monotone.map_sup u v)]
    refine Finset.sup'_congr _ rfl fun ys0 _ => ?_
    rw [Function.comp_apply, h₂, Real.exp_log (h₁ _ _)]
    exact hpre m _ _ fun i hi => IteSnoc.eq.Ite.of.Le hi ys0 b _


-- created on 2020-12-20
-- updated on 2026-11-30
