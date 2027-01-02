import Instance.Coe.Type.FunctionFin1
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Lemma.Random.IsHiddenMarkovPrPi.IsDiscreteHMMPi
import Syntax.Order.Max
import Def.Function.Type
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Finset.Max
import Class.Algebra.BigOperators.Reduced
import Instance.HAdd.Function.Type.Function
import Lemma.Fin.IteSnoc.eq.Ite.of.Le
import Lemma.Fin.Snoc_Last.eq.Last
import Lemma.Finset.SupUniv.eq.SupUnivSupUnivSnoc
import Lemma.Finset.SupAdd.eq.AddSup
import Lemma.Random.All_ImpAll_Eq.IsHiddenMarkovFac
import Lemma.Random.IsHiddenMarkovFacPi.All_Eq_Prob_JointGetS_SliceAdd_1.IsHiddenMarkovPrPi
import Instance.GetElem.FunctionNat.Nat.Type.Fun_True
import Theorem.GetElem.EqGet.Nat.FunctionNat
open Fin Finset MeasureTheory Measure Random IsDiscreteHMM Fun
open scoped ENNReal.ToRealCoe Matrix FinSingleton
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
  {s : (t : ℕ) → (Fin (t + 1) → Y) → ℝ}
  {e : ℕ → Y → ℝ}
  {G : Y → Y → ℝ}
-- given
  (h₀ : IsDiscreteHMM π x y)
  (h_pyy : ∀ i j : ℕ, SinglePSpace π (y[i], y[j]))
  (h₁ : ∀ (t : ℕ) («\sf{y}» : ℕ → Y), (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) : ℝ) > 0)
  (h₂ : ∀ (t : ℕ) («\sf{y}» : ℕ → Y), s t «\sf{y}»[:(t + 1 : ℕ)] = (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = «\sf{y}»[:t + 1]) : ℝ).log)
  (h₃ : ∀ (t : ℕ) («\sf{y}» : ℕ → Y), e[t] «\sf{y}»[t] = (ℙ[π](x[t] = «\sf{x}»[t] | y[t] = «\sf{y}»[t]) : ℝ).log)
  (h₄ : ∀ i («\sf{y}» : ℕ → Y),
    G «\sf{y}»[i + 1] «\sf{y}»[i] = (ℙ[π](y[i + 1] = «\sf{y}»[i + 1] | y[i] = «\sf{y}»[i]) : ℝ).log) :
-- imply
  let x' (t : ℕ) (yₜ : Y) : ℝ :=
    max[«\sf{y}» : Fin t → Y] s t («\sf{y}» ++ (yₜ : Fin 1 → Y))
  (∀ t, x'[t + 1] = e[t + 1] + (G + x'[t])ᵀ.max) ∧
    max[«\sf{y}» : Fin n → Y] (ℙ[π](x[:n] = «\sf{x}»[:n] ∧ y[:n] = «\sf{y}») : ℝ) =
      x'[n - 1].max.exp := by
-- proof
  intro x'
  have h₅ : ∀ (t : ℕ) (yₜ : Y), x'[t] yₜ = max[«\sf{y}» : Fin t → Y] s t («\sf{y}» ++ (yₜ : Fin 1 → Y)) :=
    fun _ _ => rfl
  have hX : (ReferenceMeasure.measure : Measure X) = Measure.count := CountableMeasure.measure_eq_count
  have hY : (ReferenceMeasure.measure : Measure Y) = Measure.count := CountableMeasure.measure_eq_count
  have : ∀ i : ℕ, SinglePSpace π y[i] := fun i => SinglePSpace.of.SinglePSpace.fst (h_pyy i i)
  have := h_pyy
  have : ∀ k : ℕ, SinglePSpace π (x[:k], y[:k]) := fun k => inferInstance
  have hQ : ∀ (ys : ℕ → Y) (k : ℕ), (ℙ[π](x[:(k : ℤ)] = «\sf{x}»[:(k : ℤ)] ∧ y[:(k : ℤ)] = ys[:(k : ℤ)]) : ℝ₊) =
      π {ω | (∀ i < k, x[i] ω = «\sf{x}»[i]) ∧ ∀ i < k, y[i] ω = ys[i]} := by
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
  have hM : ∀ (t : ℕ) (ys : ℕ → Y), π {ω | (∀ i < t + 1, x[i] ω = «\sf{x}»[i]) ∧ ∀ i < t + 1, y[i] ω = ys[i]} ≠ 0 := fun t ys h0 => by
    apply (h₁ t ys).ne'
    have h' := hQ ys (t + 1)
    push_cast at h'
    rw [h'.trans h0]
    rfl
  have hE : ∀ (t : ℕ) (yₜ : Y), (0 : ℝ) < (ℙ[π](x[t] = «\sf{x}»[t] | y[t] = yₜ) : ℝ) := by
    intro t yₜ
    have hdiv := Prob_Cond.eq.Div.SinglePSpacePi inferInstance (π := π) (x := x[t]) (y := y[t])
      «\sf{x}»[t] yₜ
    show 0 < (ℙ[π](x[t] = «\sf{x}»[t] | y[t] = yₜ) : ℝ₊).toReal
    rw [hdiv]
    have hsub : {ω | (∀ i < t + 1, x[i] ω = «\sf{x}»[i]) ∧ ∀ i < t + 1, y[i] ω = (fun _ => yₜ) i} ⊆ x[t] ⁻¹' {«\sf{x}»[t]} ∩ y[t] ⁻¹' {yₜ} :=
      fun ω h => ⟨h.1 t (by omega), h.2 t (by omega)⟩
    have hne : π (x[t] ⁻¹' {«\sf{x}»[t]} ∩ y[t] ⁻¹' {yₜ}) ≠ 0 := fun h0 => hM t (fun _ => yₜ) (measure_mono_null hsub h0)
    exact ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hne, measure_ne_top _ _⟩).ne'
      (ENNReal.div_lt_top (measure_ne_top _ _) (fun h0 => hne (measure_mono_null Set.inter_subset_right h0))).ne
  have hT : ∀ (i : ℕ) (yₜ b : Y), (0 : ℝ) < (ℙ[π](y[i + 1] = yₜ | y[i] = b) : ℝ) := by
    intro i yₜ b
    have hdiv := Prob_Cond.eq.Div.SinglePSpacePi inferInstance (π := π) (x := y[i + 1]) (y := y[i]) yₜ b
    show 0 < (ℙ[π](y[i + 1] = yₜ | y[i] = b) : ℝ₊).toReal
    rw [hdiv]
    have hsub : {ω | (∀ k < i + 1 + 1, x[k] ω = «\sf{x}»[k]) ∧ ∀ k < i + 1 + 1, y[k] ω = (fun k => if k = i + 1 then yₜ else b) k} ⊆ y[i + 1] ⁻¹' {yₜ} ∩ y[i] ⁻¹' {b} :=
      fun ω h => ⟨by simpa using h.2 (i + 1) (by omega), by simpa using h.2 i (by omega)⟩
    have hne : π (y[i + 1] ⁻¹' {yₜ} ∩ y[i] ⁻¹' {b}) ≠ 0 := fun h0 => hM (i + 1) (fun k => if k = i + 1 then yₜ else b) (measure_mono_null hsub h0)
    exact ENNReal.toReal_pos (ENNReal.div_pos_iff.mpr ⟨hne, measure_ne_top _ _⟩).ne'
      (ENNReal.div_lt_top (measure_ne_top _ _) (fun h0 => hne (measure_mono_null Set.inter_subset_right h0))).ne
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ → (ℕ → Y) → ℝ, ∀ (t : ℕ) (ys : ℕ → Y), P[t] ys = (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = ys[:t + 1]) : ℝ) := ⟨fun t ys => (ℙ[π](x[:t + 1] = «\sf{x}»[:t + 1] ∧ y[:t + 1] = ys[:t + 1]) : ℝ), fun _ _ => rfl⟩
  have h₁ : ∀ (t : ℕ) (ys : ℕ → Y), P[t] ys > 0 := fun t ys => by rw [hPdef]; exact h₁ t ys
  have h₀ : IsHiddenMarkovFac π x y («\sf{x}») P := IsHiddenMarkovFacPi.All_Eq_Prob_JointGetS_SliceAdd_1.IsHiddenMarkovPrPi (IsHiddenMarkovPrPi.IsDiscreteHMMPi h₀) hPdef
  have hs : ∀ (t : ℕ) (ys : Fin t → Y) (b : Y),
      s t (ys ++ (b : Fin 1 → Y)) = (P[t] (fun i => if h : i < t then ys ⟨i, h⟩ else b)).log := by
    intro t ys b
    have hp : ((fun i : ℕ => if h : i < t then ys ⟨i, h⟩ else b)[:(t + 1 : ℕ)] : Fin (t + 1) → Y) =
        ys ++ (b : Fin 1 → Y) := by
      refine Eq.trans ?_ (Fin.append_right_eq_snoc ys (b : Fin 1 → Y)).symm
      funext i
      change (if h : i.val < t then ys ⟨i.val, h⟩ else b) = Fin.snoc (α := fun _ => Y) ys b i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp [j.isLt]
    rw [← hp, hPdef]
    exact h₂ t (fun i => if h : i < t then ys ⟨i, h⟩ else b)
  have hpre := All_ImpAll_Eq.IsHiddenMarkovFac h₀
  have he : ∀ (t : ℕ) (yₜ : Y),
      e[t] yₜ = (ℙ[π](x[t] = «\sf{x}»[t] | y[t] = yₜ) : ℝ).log :=
    fun t yₜ => h₃ t (fun _ => yₜ)
  have hG : ∀ (i : ℕ) (yₜ b : Y), G yₜ b = (ℙ[π](y[i + 1] = yₜ | y[i] = b) : ℝ).log := fun i yₜ b => by
    simpa using h₄ i (fun k => if k = i + 1 then yₜ else b)
  have hTt := hT
  have hGt := hG
  have hstep : ∀ (t : ℕ) (yₜ b : Y) (ys0 : Fin t → Y),
      s (t + 1) (Fin.snoc (α := fun _ => Y) ys0 b ++ (yₜ : Fin 1 → Y)) =
        s t (ys0 ++ (b : Fin 1 → Y)) + G yₜ b + e[t + 1] yₜ := by
    intro t yₜ b ys0
    simp only [GetElem.nat_apply] at hTt hGt he hE hs h₁ ⊢
    rw [hs, hs, (h₀ _).2 t, hpre t _ _ fun i hi => IteSnoc.eq.Ite.of.Le hi ys0 b yₜ]
    rw [dite_eq_right (lt_irrefl (t + 1)), dite_eq_left (Nat.lt_succ_self t), Snoc_Last.eq.Last,
      Real.log_mul (h₁ _ _).ne' (mul_pos (hTt t yₜ b) (hE _ yₜ)).ne', Real.log_mul (hTt t yₜ b).ne' (hE _ yₜ).ne', hGt t yₜ b, he]
    ring
  refine ⟨fun t => ?_, ?_⟩
  ·
    funext yₜ
    change x'[t + 1] yₜ = e[t + 1] yₜ + (fun b : Y => fun c : Y => G c b + x'[t] b).max yₜ
    rw [Function.max, Finset.sup'_apply]
    rw [h₅, SupUniv.eq.SupUnivSupUnivSnoc]
    simp only [hstep, SupAdd.eq.AddSup]
    rw [add_comm]
    congr 1
    refine Finset.sup'_congr _ rfl fun b _ => ?_
    show _ = G yₜ b + x'[t] b
    rw [h₅, add_comm]
  ·
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
    simp only [Nat.add_sub_cancel]
    have pad : ∀ (k : ℕ) (c : Y) (w : Fin k → Y), ((fun i : ℕ => if h : i < k then w ⟨i, h⟩ else c)[:k] : Fin k → Y) = w := by
      intro k c w
      funext i
      exact dite_eq_left (show i.val + 0 < k from i.isLt)
    have e : ∀ «\sf{y}» : Fin (m + 1) → Y, (ℙ[π](x[:(m + 1 : ℕ)] = «\sf{x}»[:(m + 1 : ℕ)] ∧ y[:(m + 1 : ℕ)] = «\sf{y}») : ℝ) = P[m + 1 - 1] (fun i => if h : i < m + 1 then «\sf{y}» ⟨i, h⟩ else Classical.arbitrary Y) := by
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
    rw [Function.comp_apply, hs, Real.exp_log (h₁ _ _)]
    exact hpre m _ _ fun i hi => IteSnoc.eq.Ite.of.Le hi ys0 b _


-- created on 2020-12-20
-- updated on 2027-01-02
