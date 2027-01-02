module
public import Mathlib
public import Mathlib.Algebra.Field.Power
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Theorem.Analysis.Section_5_1.Part9
public import Theorem.Analysis.Section_5_3.Part12
public import Theorem.Analysis.Section_5_epilogue.Part5
public import Theorem.Analysis.Section_6_1.Part24
public import Abbrev.Sequence.Prop.FunctionNatRat.FunctionNatRat
public import Theorem.Analysis.Section_6_epilogue.Part2
public import Theorem.Analysis.Section_7_2.Part7
public import Abbrev.Series.Series.Int
public import Abbrev.Analysis.Section_7_3


public section

/-!
# Analysis I, Section 7.3: Sums of non-negative numbers

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- Equivalent characterizations of convergence of nonnegative series.
- Cauchy condensation test.

-/
namespace Chapter7

open Real

theorem Series.partial_of_nonneg {s : Series} (h : s.nonneg) : Monotone s.partial := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hij)
    (fun n _ _ => h n)

/-- Proposition 7.3.1 -/
theorem Series.converges_of_nonneg_iff {s: Series} (h: s.nonneg) : s.converges ↔ ∃ M, ∀ N, s.partial N ≤ M := by
  -- This broadly follows the argument in the text, though for one direction I choose to use Mathlib routines rather than Chapter6 results.
  constructor
  . intro hconv
    obtain ⟨L, hL⟩ := hconv
    exact ⟨L, fun N => (partial_of_nonneg h).ge_of_tendsto hL N⟩
  intro hbound
  obtain hinfin | hfin := tendsto_atTop_of_monotone (partial_of_nonneg h)
  . choose M hM using hbound
    choose N hN using (hinfin.eventually_gt_atTop M).exists
    grind
  assumption

theorem Series.sum_of_nonneg_lt {s: Series} (h: s.nonneg) {M:ℝ} (hM: ∀ N, s.partial N ≤ M) : s.sum ≤ M := by
  have : ∃ M, ∀ N, s.partial N ≤ M  := by use M
  rw [←converges_of_nonneg_iff h] at this; simp [sum, this]
  have hconv := this.choose_spec; simp [convergesTo] at hconv; exact le_of_tendsto' hconv hM

theorem Series.partial_le_sum_of_nonneg {s: Series} (hnon: s.nonneg) (hconv: s.converges) (N : ℤ) :
  s.partial N ≤ s.sum := by
  apply (partial_of_nonneg hnon).ge_of_tendsto
  simp [sum, hconv]; exact hconv.choose_spec

/-- Some useful nonnegativity lemmas for later applications. -/
theorem Series.partial_nonneg {s: Series} (hnon: s.nonneg) (N : ℤ) : 0 ≤ s.partial N := by
  simp [Series.partial]; apply Finset.sum_nonneg; aesop

theorem Series.sum_of_nonneg {s:Series} (hnon: s.nonneg) : 0 ≤ s.sum := by
  by_cases h: s.converges <;> simp [Series.sum, h]
  exact ge_of_tendsto' h.choose_spec (partial_nonneg hnon)

/-- Proposition 7.3.4 (Cauchy criterion) -/
theorem Series.cauchy_criterion {s:Series} (hm: s.m = 1) (hs:s.nonneg) (hmono: ∀ n ≥ 1, s.seq (n+1) ≤ s.seq n) : s.converges ↔ (fun k ↦ 2^k * s.seq (2^k): Series).converges := by
  -- This proof is written to follow the structure of the original text.
  set t := (fun k ↦ 2^k * s.seq (2^k):Series)
  have ht: t.nonneg := by intro n; by_cases h: n ≥ 0 <;> simp [t,h]; grind
  have hmono' : ∀ n ≥ 1, ∀ m ≥ n, s.seq m ≤ s.seq n := by
    intro n hn m hm; obtain ⟨ k, rfl ⟩ := Int.le.dest hm; clear hm
    induction' k with k hk; simp
    convert (hmono (n+k) (by grind)).trans hk using 2; grind
  have htm : t.m = 0 := by simp [t]
  rw [converges_of_nonneg_iff hs, converges_of_nonneg_iff ht]
  set S := s.partial
  set T := t.partial
  have Lemma_7_3_6 (K:ℕ) : S (2^(K+1) - 1) ≤ T K ∧ T K ≤ 2 * S (2^K) := by
    induction' K with K hK
    . simp [S,T,Series.partial, hm, t]; grind
    observe h2K : 1 ≤ 2^K; observe h2K' : 1 ≤ 2^(K+1)
    choose hK1 hK2 using hK
    have claim1 : T (K + 1) = T K + 2^(K+1) * s.seq (2^(K+1)) := by apply t.partial_succ; grind
    have claim2a : S (2^(K+1)) ≥ S (2^K) + 2^K * s.seq (2^(K+1)) := calc
      _ = S (2^K) + ∑ n ∈ .Ioc (2^K) (2^(K+1)), s.seq n := by
        have : Disjoint (Finset.Icc s.m (2^K)) (Finset.Ioc (2^K) (2^(K+1))) := by
          rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp at hx hy; linarith
        convert Finset.sum_union this
        ext x; simp; constructor
        . intro ⟨h1, h2⟩; simp [h1, h2, le_or_gt]
        rintro (⟨ h1, h2 ⟩ | ⟨ h1, h2 ⟩)
        . simp [h1,pow_succ']; linarith
        simp [h2, hm]; grind
      _ ≥ S (2^K) + ∑ n ∈ .Ioc ((2:ℤ)^K) (2^(K+1)), s.seq (2^(K+1)) := by
        gcongr with n hn; simp at hn; exact hmono' _ (by grind) _ hn.2
      _ = _ := by simp [pow_succ']; left; ring_nf; norm_cast
    have claim2 : 2 * S (2^(K+1)) ≥ 2 * S (2^K) + 2^(K+1) * s.seq (2^(K+1)) := by
      nth_rewrite 2 [pow_succ']; grind
    have claim3 : S (2^(K+1+1) - 1) ≤ S (2^(K+1)-1) + 2^(K+1) * s.seq (2^(K+1)) := calc
      _ = S (2^(K+1)-1) + ∑ n ∈ .Icc (2^(K+1)) (2^(K+1+1)-1), s.seq n := by
        have : Disjoint (Finset.Icc s.m (2^(K+1)-1)) (Finset.Icc (2^(K+1)) (2^(K+1+1)-1)) := by
          rw [Finset.disjoint_iff_ne]; intro x hx y hy; simp at hx hy; linarith
        convert Finset.sum_union this
        ext; simp; constructor
        . intro ⟨h1, h2⟩; simp [h1, h2]; omega
        rintro (⟨ h1, h2 ⟩ | ⟨ h1, h2 ⟩)
        . simp [h1, pow_succ' _ (K+1)]; linarith
        simp [h2, hm]; linarith
      _ ≤ S (2^(K+1)-1) + ∑ n ∈ .Icc ((2:ℤ)^(K+1)) (2^(K+1+1)-1), s.seq (2^(K+1)) := by
        gcongr with n hn; simp at hn; apply hmono' _ _ _ hn.1; linarith
      _ = _ := by simp [pow_succ']; left; ring_nf; norm_cast
    simp; constructor <;> grind
  constructor
  . intro ⟨ M, hM ⟩; use 2*M; intro N; obtain hN | hN := lt_or_ge N 0
    . simp [T, Series.partial, htm, hN]; convert hM 0; simp [S, Series.partial, hm]
    rw [Int.eq_natCast_toNat.mpr hN]; apply (Lemma_7_3_6 N.toNat).2.trans; grind
  intro ⟨ M, hM ⟩; use M; intro K'; obtain hK' | hK' := lt_or_ge K' 1
  . simp [S, Series.partial, hm, hK']
    convert hM (-1)
    exact (partial_of_lt (s := t) (N := -1) (by rw [htm]; omega)).symm
  set K := (K'-1).toNat; have hK : K' = K + 1 := by rw [Int.toNat_of_nonneg (by linarith)]; abel
  calc
    _ ≤ S (2 ^ (K+1) - 1) := by
      apply partial_of_nonneg hs; rw [hK]
      generalize K = n; induction' n with n hn; simp
      simp [pow_succ] at *; linarith
    _ ≤ T K := (Lemma_7_3_6 K).1
    _ ≤ M := hM K

/-- Corollary 7.3.7 -/
theorem Series.converges_qseries (q: ℝ) (hq: q > 0) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series).converges ↔ (q>1) := by
  -- This proof is written to follow the structure of the original text.
  set s := (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series)
  have hs : s.nonneg := by intro n; simp [s]; by_cases h : 1 ≤ n <;> simp [h]; positivity
  let f : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ) ^ q
  have hf : ∀ n, 0 ≤ f n := fun n => by unfold f; positivity
  have heq (n : ℕ) : s.partial n = ∑ m ∈ Finset.range n, f m := by
    simp [Series.partial, s, f]
    set e : ℕ ↪ ℤ := {
      toFun n := n+1
      inj' := by
        intro a b h
        apply_fun (fun z : ℤ => z - 1) at h
        simpa using h
    }
    have he : Finset.Icc (1 : ℤ) (n : ℤ) = (Finset.range n).map e := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, e]
      constructor
      . intro ⟨h1, h2⟩
        refine ⟨(x - 1).toNat, ?_, ?_⟩
        . omega
        . change ((x - 1).toNat : ℤ) + 1 = x
          rw [Int.toNat_of_nonneg (by omega)]
          ring
      · rintro ⟨k, hk, rfl⟩
        change 1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ n
        omega
    rw [he, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro m hm
    have hem : e m = (m : ℤ) + 1 := rfl
    rw [hem]
    simp [show (1 : ℤ) ≤ (m : ℤ) + 1 by omega]

  have tail (a: ℤ → ℝ) (L:ℝ) : Filter.atTop.Tendsto a (nhds L) ↔ Filter.atTop.Tendsto (fun n:ℕ ↦ a n) (nhds L) := by
    simp_rw [Metric.tendsto_atTop]
    constructor
    · intro h ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N.toNat, ?_⟩
      intro n hn
      have hNn : N ≤ n := le_trans (Int.self_le_toNat N) (by exact_mod_cast hn)
      simpa using hN n hNn
    · intro h ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, ?_⟩
      intro n hn
      have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg N) hn
      have : N ≤ n.toNat := (Int.le_toNat hn0).mpr hn
      simpa [Int.toNat_of_nonneg hn0] using hN _ this
  have hiff : Summable f ↔ q > 1 := by
    convert summable_one_div_nat_add_rpow 1 q using 4 with n
    rw [abs_of_nonneg]; positivity
  rw [← hiff]
  constructor
  · intro h
    obtain ⟨M, hM⟩ := (converges_of_nonneg_iff hs).mp h
    exact summable_of_sum_range_le hf (fun n => (heq n).symm.le.trans (hM n))
  · intro h
    refine ⟨∑' n, f n, (tail _ _).mpr ?_⟩
    simp_rw [heq]
    exact h.tendsto_sum_tsum_nat

/-- Remark 7.3.8 -/
theorem Series.zeta_eq {q:ℝ} (hq: q > 1) : (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ q : Series).sum = riemannZeta q := by
  -- `riemannZeta` is defined over the complex numbers, so some preliminary work is needed to specialize to the reals.
  set L := ∑' n:ℕ, 1 / (n+1:ℝ)^q
  have hL : L = riemannZeta q := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_cast)]
    convert Complex.ofReal_tsum _ with n
    simp [Complex.ofReal_cpow (x := n+1) (by positivity) _]
  rw [←hL]
  norm_cast; apply sum_of_converges
  have : Summable (fun (n : ℕ)↦ 1 / (n+1:ℝ) ^ q) := by
    convert (summable_one_div_nat_add_rpow 1 q).mpr hq using 4 with n
    rw [abs_of_nonneg]; positivity
  have tail (a: ℤ → ℝ) (L:ℝ) : Filter.atTop.Tendsto a (nhds L) ↔ Filter.atTop.Tendsto (fun n:ℕ ↦ a n) (nhds L) := by
    simp_rw [Metric.tendsto_atTop]
    constructor
    · intro h ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N.toNat, ?_⟩
      intro n hn
      have hNn : N ≤ n := le_trans (Int.self_le_toNat N) (by exact_mod_cast hn)
      simpa using hN n hNn
    · intro h ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, ?_⟩
      intro n hn
      have hn0 : 0 ≤ n := le_trans (Nat.cast_nonneg N) hn
      have : N ≤ n.toNat := (Int.le_toNat hn0).mpr hn
      simpa [Int.toNat_of_nonneg hn0] using hN _ this
  unfold convergesTo
  rw [tail _ L]
  convert Summable.tendsto_sum_tsum_nat this with n
  simp [Series.partial]
  set e : ℕ ↪ ℤ := {
    toFun n := n+1
    inj' := by
      intro a b h
      apply_fun (fun z : ℤ => z - 1) at h
      simpa using h
  }
  convert Finset.sum_map _ e _ using 2 with n _ m hm
  . ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, e]
    constructor
    . intro ⟨h1, h2⟩
      refine ⟨(x - 1).toNat, ?_, ?_⟩
      . omega
      . change ((x - 1).toNat : ℤ) + 1 = x
        rw [Int.toNat_of_nonneg (by omega)]
        ring
    · rintro ⟨k, hk, rfl⟩
      change 1 ≤ (k : ℤ) + 1 ∧ (k : ℤ) + 1 ≤ n
      omega
  have hem : e m = (m : ℤ) + 1 := rfl
  rw [hem]
  simp [show (1 : ℤ) ≤ (m : ℤ) + 1 by omega]

theorem Series.Basel_problem :  (mk' (m := 1) fun n ↦ 1 / (n:ℝ) ^ 2 : Series).sum = Real.pi ^ 2 / 6 := by
  have := zeta_eq (show 2 > 1 by norm_num)
  simp [Complex.ofReal_ofNat, riemannZeta_two] at this
  simpa [←Complex.ofReal_inj]

end Chapter7
