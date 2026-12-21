module
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Initialize.Tactic.Attr.Basic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Notation.Analysis.Real.Numbers
open Finset MeasureTheory
open scoped ENNReal Nat


/-- Number of coordinates of `ω` equal to `a`. -/
@[expose] public def countVec {α : Type*} [DecidableEq α] {n : ℕ} (ω : Fin n → α) (a : α) : ℕ :=
  ∑ i : Fin n, if ω[i] = a then 1 else 0

/-- Decrement the count of one letter. -/
def predCount {α : Type*} [DecidableEq α] (c : α → ℕ) (a : α) : α → ℕ :=
  Function.update c a (c a - 1)

/-- Samples whose empirical counts are exactly `c`. -/
@[expose] public def empiricalSet {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) (c : α → ℕ) :
  Finset (Fin n → α) :=
  {ω | ∀ a, countVec ω a = c a}

private lemma countVec_eq_card
  [DecidableEq α]
  {n : ℕ}
-- given
  (ω : Fin n → α) (a : α) :
-- imply
  countVec ω a = #{i : Fin n | ω[i] = a} := by
-- proof
  simp only [countVec]
  exact Finset.sum_boole (fun i : Fin n => ω[i] = a) univ

private lemma countVec_cons
  [DecidableEq α]
  {n : ℕ}
-- given
  (x b : α) (p : Fin n → α) :
-- imply
  countVec (Fin.cons x p) b = countVec p b + if x = b then 1 else 0 := by
-- proof
  unfold countVec
  change (∑ i : Fin (n + 1), if (Fin.cons x p : Fin (n + 1) → α) i = b then 1 else 0) =
    (∑ i : Fin n, if p[i] = b then 1 else 0) + (if x = b then 1 else 0)
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]
  rfl

private lemma sum_predCount
  [Fintype α] [DecidableEq α]
  {n : ℕ}
  {c : α → ℕ} {a : α}
-- given
  (h_a : c a > 0) (h_sum : ∑ i, c i = n + 1) :
-- imply
  ∑ i, predCount c a i = n := by
-- proof
  have hupd : ∑ i, predCount c a i = c a - 1 + ∑ i ∈ univ \ {a}, c i := by
    simpa [predCount] using Finset.sum_update_of_mem (mem_univ a) c (c a - 1)
  have herase : c a + ∑ i ∈ univ.erase a, c i = ∑ i, c i :=
    Finset.add_sum_erase univ c (mem_univ a)
  have hdiff : univ.erase a = univ \ {a} := by ext; simp
  rw [hdiff] at herase
  have hca : 0 < c a := h_a
  have hsum_eq : ∑ i, c i = n + 1 := h_sum
  omega

private lemma prod_factorial_predCount
  [Fintype α] [DecidableEq α]
  {c : α → ℕ} {a : α}
-- given
  (h_a : c a > 0) :
-- imply
  ∏ i, (c i)! = c a * ∏ i, (predCount c a i)! := by
-- proof
  have hca : 0 < c a := h_a
  have hfac : (c a)! = c a * (c a - 1)! := by
    rw [show c a = c a - 1 + 1 by omega, Nat.factorial_succ]
    simp
  have hfun :
    (fun i => (predCount c a i)!) = Function.update (fun i => (c i)!) a ((c a - 1)!) := by
    funext i
    if hi : i = a then
      simp [predCount, hi]
    else
      simp [predCount, Function.update_of_ne hi]
  calc
    _ = (c a)! * ∏ i ∈ univ.erase a, (c i)! := by
      rw [← Finset.mul_prod_erase univ (fun i => (c i)!) (mem_univ a)]
    _ = c a * ((c a - 1)! * ∏ i ∈ univ.erase a, (c i)!) := by
      rw [hfac]
      ring
    _ = c a * ∏ i, (predCount c a i)! := by
      rw [hfun, Finset.prod_update_of_mem (mem_univ a)]
      have hdiff : univ.erase a = univ \ {a} := by ext; simp
      rw [hdiff]

private lemma mul_multinomial_predCount
  [Fintype α] [DecidableEq α]
  {n : ℕ}
  {c : α → ℕ} {a : α}
-- given
  (h_a : c a > 0) (h_sum : ∑ i, c i = n + 1) :
-- imply
  c a * Nat.multinomial univ c = (n + 1) * Nat.multinomial univ (predCount c a) := by
-- proof
  have hsum' : ∑ i, predCount c a i = n := sum_predCount (c := c) (a := a) h_a h_sum
  have hspec := Nat.multinomial_spec univ c
  have hspec' := Nat.multinomial_spec univ (predCount c a)
  rw [h_sum] at hspec
  rw [hsum'] at hspec'
  have hprod := prod_factorial_predCount (c := c) (a := a) h_a
  apply Nat.mul_left_cancel (Nat.prod_factorial_pos (s := univ) (f := predCount c a))
  calc
    _ = (c a * ∏ i, (predCount c a i)!) * Nat.multinomial univ c := by
      ring
    _ = (∏ i, (c i)!) * Nat.multinomial univ c := by
      rw [← hprod]
    _ = (n + 1)! := hspec
    _ = (n + 1) * n ! := Nat.factorial_succ n
    _ = (n + 1) * ((∏ i, (predCount c a i)!) * Nat.multinomial univ (predCount c a)) := by
      rw [← hspec']
    _ = (∏ i, (predCount c a i)!) * ((n + 1) * Nat.multinomial univ (predCount c a)) := by
      ring

private lemma sum_multinomial_predCount
  [Fintype α] [DecidableEq α]
  {n : ℕ}
  {c : α → ℕ}
-- given
  (h_sum : ∑ a, c a = n + 1) :
-- imply
  ∑ a ∈ univ.filter (fun a => c a > 0), Nat.multinomial univ (predCount c a) =
    Nat.multinomial univ c := by
-- proof
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  rw [Finset.mul_sum]
  have hterm : ∀ a ∈ univ.filter (fun a => c a > 0),
    (n + 1) * Nat.multinomial univ (predCount c a) = c a * Nat.multinomial univ c := by
    intro a ha
    exact (mul_multinomial_predCount (c := c) (a := a) (mem_filter.mp ha).2 h_sum).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_filter]
  have hzero : ∑ a, (if c a > 0 then c a else 0) = ∑ a, c a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rfl
    · omega
  rw [hzero, h_sum]

private lemma card_empiricalSet
  [Fintype α] [DecidableEq α]
  {n : ℕ}
  {c : α → ℕ}
-- given
  (h_sum : ∑ a, c a = n) :
-- imply
  #(empiricalSet n c) = Nat.multinomial univ c := by
-- proof
  induction n generalizing c with
  | zero =>
    have hc : ∀ a, c a = 0 := by
      intro a
      have hle : c a ≤ ∑ i, c i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    have hempty : ∀ (ω : Fin 0 → α) (a : α), countVec ω a = 0 := by
      intro ω a
      simp [countVec]
    have hset : empiricalSet 0 c = univ := by
      ext ω
      simp [empiricalSet, hempty, hc]
    rw [hset, card_univ]
    have hcard : Fintype.card (Fin 0 → α) = 1 := by simp
    rw [hcard, Nat.multinomial]
    simp [hc, Nat.factorial_zero]
  | succ n ih =>
    let support := univ.filter (fun a => 0 < c a)
    let source := support.sigma (fun a => empiricalSet n (predCount c a))
    have hcard_source : #source = ∑ a ∈ support, Nat.multinomial univ (predCount c a) := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun a ha => ?_
      exact ih (c := predCount c a) (sum_predCount (c := c) (a := a) (mem_filter.mp ha).2 h_sum)
    have hbij : #source = #(empiricalSet (n + 1) c) := by
      apply Finset.card_bij (s := source) (t := empiricalSet (n + 1) c)
        (i := fun p _ => Fin.cons p.1 p.2)
      ·
        intro p hp
        simp only [source, mem_sigma, support, mem_filter, mem_univ, true_and, empiricalSet] at hp ⊢
        obtain ⟨ha, hω⟩ := hp
        intro b
        have ha0 : 0 < c p.1 := ha
        have htail : countVec p.2 b = predCount c p.1 b := hω b
        rw [countVec_cons, htail]
        if hb : p.1 = b then
          have hb0 : 0 < c b := hb ▸ ha0
          rw [predCount, hb, Function.update_self, ite_eq_left rfl]
          change c b - 1 + 1 = c b
          omega
        else
          rw [predCount, Function.update_of_ne (Ne.symm hb), ite_eq_right hb]
          simp
      ·
        intro p₁ _ p₂ _ heq
        cases p₁ with
        | mk a₁ ω₁ =>
          cases p₂ with
          | mk a₂ ω₂ =>
            obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq
            rfl
      ·
        intro ω hω
        refine ⟨⟨ω[0], Fin.tail ω⟩, ?_, ?_⟩
        ·
          simp only [source, mem_sigma, support, mem_filter, mem_univ, true_and]
          have hcount : ∀ a, countVec ω a = c a := by simpa [empiricalSet] using hω
          have hpos : 0 < c ω[0] := by
            have hone : 0 ∈ univ.filter (fun i : Fin (n + 1) => ω[i] = ω[0]) := by simp
            have hcard : 0 < #{i : Fin (n + 1) | ω[i] = ω[0]} := Finset.card_pos.mpr ⟨0, hone⟩
            rwa [← hcount, countVec_eq_card]
          refine ⟨hpos, ?_⟩
          simp only [empiricalSet, mem_filter, mem_univ, true_and]
          intro b
          have hcons : countVec (Fin.cons ω[0] (Fin.tail ω)) b = c b := by
            rw [show Fin.cons ω[0] (Fin.tail ω) = ω from Fin.cons_self_tail ω]
            exact hcount b
          rw [countVec_cons] at hcons
          if hb : ω[0] = b then
            have hb0 : 0 < c b := hb ▸ hpos
            simp [predCount, hb] at hcons ⊢
            omega
          else
            rw [predCount, Function.update_of_ne (Ne.symm hb)]
            simp only [hb, ite_false, add_zero] at hcons
            exact hcons
        · exact Fin.cons_self_tail ω
    rw [← hbij, hcard_source]
    simpa [support] using sum_multinomial_predCount (c := c) h_sum

private lemma pi_singleton_count
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ}
-- given
  (μ : PMF α) (ω : Fin n → α) :
-- imply
  (Measure.pi fun _ : Fin n => μ.toMeasure) {ω} =
    ∏ a, (μ a : ℝ₊) ^ countVec ω a := by
-- proof
  rw [Measure.pi_singleton]
  change (∏ i : Fin n, μ.toMeasure {ω[i]}) = ∏ a, (μ a : ℝ₊) ^ countVec ω a
  have hsing : ∀ i : Fin n, μ.toMeasure {ω[i]} = (μ ω[i] : ℝ₊) := fun i =>
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  simp_rw [hsing]
  rw [← Finset.prod_fiberwise' (univ : Finset (Fin n)) (fun i => ω[i]) (fun a => (μ a : ℝ₊))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Finset.prod_const, countVec_eq_card]

private lemma measure_empiricalSet
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ}
-- given
  (μ : PMF α) (c : α → ℕ) :
-- imply
  (Measure.pi fun _ : Fin n => μ.toMeasure) (empiricalSet n c : Set (Fin n → α)) =
    #(empiricalSet n c) * ∏ a, (μ a : ℝ₊) ^ c a := by
-- proof
  let s := empiricalSet n c
  have hs : (s : Set (Fin n → α)) = ⋃ ω ∈ s, {ω} := by
    ext ω
    simp
  rw [hs]
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin n → α)) (fun ω => ({ω} : Set _)) := by
    intro ω _ ω' _ hne
    exact Set.disjoint_singleton.2 hne
  rw [measure_biUnion_finset hdisj (fun ω _ => measurableSet_singleton ω)]
  have hmass : ∀ ω ∈ s, (Measure.pi fun _ : Fin n => μ.toMeasure) {ω} =
    ∏ a, (μ a : ℝ₊) ^ c a := by
    intro ω hω
    rw [pi_singleton_count]
    have hω' : ∀ a, countVec ω a = c a := by simpa [s, empiricalSet] using hω
    simp [hω']
  rw [Finset.sum_congr rfl hmass, Finset.sum_const, nsmul_eq_mul]

/--
An i.i.d. sample of length `n` from a finite alphabet hits one empirical count `c`
with the multinomial probability. This is the finite-alphabet input to Sanov's theorem:
the law of the empirical measure on a single type is `n! / ∏ (c a)! · ∏ μ(a)^{c a}`.
-/
@[path]
private lemma main
  [Fintype α] [DecidableEq α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  {n : ℕ} {c : α → ℕ}
-- given
  (h : ∑ a, c a = n)
  (μ : PMF α) :
-- imply
  (Measure.pi fun _ : Fin n => μ.toMeasure)
    {ω : Fin n → α | ∀ a, countVec ω a = c a} =
    (Nat.multinomial univ c : ℝ₊) * ∏ a, (μ a : ℝ₊) ^ c a := by
-- proof
  have hset : {ω : Fin n → α | ∀ a, countVec ω a = c a} = empiricalSet n c := by
    ext ω
    simp [empiricalSet]
  rw [hset, measure_empiricalSet, card_empiricalSet (c := c) h]


-- created on 2026-11-01

-- updated on 2026-12-06
