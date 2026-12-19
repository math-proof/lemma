module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.Chapter6.DirectedCycles.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Real Finset DirectedCycles DirectedCycles.DirectedWalk


/--
[length_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma main
  {G : Digraph V}
  {u v u' v' : V}
  {p : DirectedWalk G u v}
-- given
  (h₀ : u = u')
  (h₁ : v = v') :
-- imply
  (p.cast h₀ h₁).length = p.length := by
-- proof
  subst h₀; subst h₁; rfl

/--
[consWalk_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma consWalk_length_path
  {G : Digraph V}
  {s : ℕ → V}
  {m : ℕ}
-- given
  (h : ∀ n : ℕ, G.Adj (s n) (s (n + 1))) :
-- imply
  (consWalk G s h m).length = m := by
-- proof
  induction m generalizing s h with
  | zero => rfl
  | succ m ih => simp [consWalk, DirectedWalk.length, ih]

/--
[mem_consWalk_support](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma mem_consWalk_support_path
  {G : Digraph V}
  {s : ℕ → V}
  {m : ℕ}
  {v : V}
-- given
  (h : ∀ n : ℕ, G.Adj (s n) (s (n + 1))) :
-- imply
  v ∈ (consWalk G s h m).support ↔ ∃ i, i ≤ m ∧ v = s i := by
-- proof
  induction m generalizing s h with
  | zero =>
    simp only [consWalk, DirectedWalk.support, List.mem_singleton]
    constructor
    ·
      intro h
      exact ⟨0, le_refl 0, h⟩
    ·
      rintro ⟨i, hi, rfl⟩
      have := Nat.le_zero.mp hi
      subst this
      rfl
  | succ m ih =>
    simp only [consWalk, DirectedWalk.support, List.mem_cons]
    constructor
    ·
      rintro (rfl | hmem)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      ·
        rw [ih] at hmem
        obtain ⟨i, hi, rfl⟩ := hmem
        exact ⟨i + 1, by omega, rfl⟩
    ·
      rintro ⟨i, hi, rfl⟩
      if hi0 : i = 0 then
        subst hi0
        exact Or.inl rfl
      else
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        subst hj
        right
        rw [ih]
        exact ⟨j, by omega, rfl⟩

/--
[consWalk_support_nodup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma consWalk_support_nodup_path
  {G : Digraph V}
  {s : ℕ → V}
  {m : ℕ}
-- given
  (h : ∀ n : ℕ, G.Adj (s n) (s (n + 1)))
  (h' : ∀ i j, i ≤ m → j ≤ m → s i = s j → i = j) :
-- imply
  (consWalk G s h m).support.Nodup := by
-- proof
  induction m generalizing s h with
  | zero => simp [consWalk, DirectedWalk.support]
  | succ m ih =>
    simp only [consWalk, DirectedWalk.support, List.nodup_cons]
    constructor
    ·
      rw [mem_consWalk_support_path]
      intro ⟨i, hi, heq⟩
      exact absurd (h' 0 (i + 1) (Nat.zero_le _) (by omega) heq) (by omega)
    ·
      apply ih (fun n => h (n + 1))
      intro i j hi hj heq
      have := h' (i + 1) (j + 1) (by omega) (by omega) heq
      omega

/--
[consWalk_tail_nodup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma consWalk_tail_nodup_path
  {G : Digraph V}
  {s : ℕ → V}
  {m : ℕ}
-- given
  (h : ∀ n : ℕ, G.Adj (s n) (s (n + 1)))
  (h₀ : m > 0)
  (h' : ∀ i j, i ≥ 1 → i ≤ m → j ≥ 1 → j ≤ m → s i = s j → i = j) :
-- imply
  (consWalk G s h m).support.tail.Nodup := by
-- proof
  cases m with
  | zero => exact (Nat.lt_irrefl 0 h₀).elim
  | succ m =>
    simp only [consWalk, DirectedWalk.support, List.tail_cons]
    apply consWalk_support_nodup_path (m := m) (fun n => h (n + 1))
    intro i j hi hj heq
    have := h' (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) heq
    omega

/--
[DirectedWalk.support_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma support_cast_path
  {u v u' v' : V}
  {G : Digraph V}
  {p : DirectedWalk G u v}
-- given
  (h₀ : u = u')
  (h₁ : v = v') :
-- imply
  (p.cast h₀ h₁).support = p.support := by
-- proof
  subst h₀; subst h₁; rfl

/--
[cycle_of_successor_labeling](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma cycle_of_successor_labeling_path
  [Fintype V]
  [DecidableEq V]
  [Nonempty V]
  [NeZero (k : ℕ)]
  {G : Digraph V} [DecidableRel G.Adj]
  {f : V → ZMod k}
-- given
  (h : IsSuccessorLabeling G k f) :
-- imply
  HasDirectedCycleDivisibleBy G k := by
-- proof
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let next (v : V) : V := (h v).choose
  have hnext_adj : ∀ v, G.Adj v (next v) := fun v => (h v).choose_spec.1
  have hnext_label : ∀ v, f (next v) = f v + 1 := fun v => (h v).choose_spec.2
  let seq (n : ℕ) : V := next^[n] v₀
  have hseq_adj : ∀ n, G.Adj (seq n) (seq (n + 1)) := by
    intro n; simp only [seq, Function.iterate_succ', Function.comp_apply]; exact hnext_adj _
  have hlabel : ∀ n, f (seq n) = f v₀ + (n : ZMod k) := by
    intro n; induction n with
    | zero => simp [seq]
    | succ n ih =>
      simp only [seq, Function.iterate_succ', Function.comp_apply]
      rw [hnext_label, ih]; push_cast; ring
  have hexists' : ∃ j : ℕ, 0 < j ∧ ∃ i, i < j ∧ seq i = seq j := by
    by_contra h; push Not at h
    have hinj : Function.Injective (fun i : Fin (Fintype.card V + 1) => seq i) := by
      intro a b hab; by_contra hne
      obtain h1 | h1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
      · exact h _ (by omega) _ h1 hab
      · exact h _ (by omega) _ h1 hab.symm
    exact absurd (Fintype.card_le_of_injective _ hinj) (by simp [Fintype.card_fin])
  set j := Nat.find hexists'
  obtain ⟨hj_pos, i, hij, hseq_eq⟩ := Nat.find_spec hexists'
  have hseq_inj : ∀ a b, a < j → b < j → seq a = seq b → a = b := by
    intro a b ha hb hab; by_contra hne
    obtain h1 | h1 := Nat.lt_or_gt_of_ne hne
    · exact Nat.find_min hexists' hb ⟨by omega, a, h1, hab⟩
    · exact Nat.find_min hexists' ha ⟨by omega, b, h1, hab.symm⟩
  have hm_pos : 0 < j - i := Nat.sub_pos_of_lt hij
  let shifted (n : ℕ) : V := seq (i + n)
  have hshifted_adj : ∀ n, G.Adj (shifted n) (shifted (n + 1)) := by
    intro n; show G.Adj (seq (i + n)) (seq (i + n + 1)); exact hseq_adj _
  have hclosed : shifted (j - i) = shifted 0 := by
    show seq (i + (j - i)) = seq (i + 0)
    exact (congrArg seq (Nat.add_sub_cancel' hij.le)).trans
      (hseq_eq.symm.trans (congrArg seq (Nat.add_zero i)).symm)
  let w := (consWalk G shifted hshifted_adj (j - i)).cast rfl hclosed
  have hdvd : k ∣ (j - i) := by
    have hfeq : (i : ZMod k) = (j : ZMod k) := by
      have := congr_arg f hseq_eq; rw [hlabel, hlabel] at this; exact add_left_cancel this
    apply (ZMod.natCast_eq_zero_iff (j - i) k).mp
    rwa [Nat.cast_sub hij.le, sub_eq_zero, eq_comm]
  refine ⟨shifted 0, w, ⟨?_, ?_⟩, ?_⟩
  ·
    rwa [main, consWalk_length_path]
  ·
    rw [support_cast_path]
    apply consWalk_tail_nodup_path hshifted_adj hm_pos
    intro a b ha hb ha' hb' heq
    have ha_le : i + a ≤ j := by
      have h1 : a ≤ j - i := hb
      have h2 : j - i + i = j := Nat.sub_add_cancel hij.le
      linarith
    have hb_le : i + b ≤ j := by
      have h1 : b ≤ j - i := hb'
      have h2 : j - i + i = j := Nat.sub_add_cancel hij.le
      linarith
    if ha_eq : i + a = j then
      if hb_eq : i + b = j then
        omega
      else
        exfalso
        have : seq (i + a) = seq (i + b) := heq
        rw [ha_eq] at this
        have hb_lt : i + b < j := Nat.lt_of_le_of_ne hb_le hb_eq
        have : seq j = seq (i + b) := this
        rw [← hseq_eq] at this
        have := hseq_inj i (i + b) hij hb_lt this
        omega
    else
      have ha_lt : i + a < j := Nat.lt_of_le_of_ne ha_le ha_eq
      if hb_eq : i + b = j then
        exfalso
        have : seq (i + a) = seq (i + b) := heq
        rw [hb_eq] at this
        rw [← hseq_eq] at this
        have := hseq_inj i (i + a) hij ha_lt this.symm
        omega
      else
        have hb_lt : i + b < j := Nat.lt_of_le_of_ne hb_le hb_eq
        have := hseq_inj (i + a) (i + b) ha_lt hb_lt heq
        omega
  ·
    rwa [main, consWalk_length_path]

/--
[exists_nat_le_div_one_add_log](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
@[path]
private lemma exists_nat_le_div_one_add_log_path
  {k : ℕ}
-- given
  (h : k ≥ 1) :
-- imply
  ∃ d : ℕ, d ≥ 1 ∧ (k : ℝ) ≤ (d : ℝ) / (1 + Real.log (1 + (d : ℝ) * (d : ℝ))) := by
-- proof
  refine ⟨25 * (k * k), ?_, ?_⟩
  ·
    have : 1 ≤ k * k := by simpa using Nat.mul_le_mul h h
    omega
  ·
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    have hd_cast : ((25 * (k * k) : ℕ) : ℝ) = 25 * (k : ℝ)² := by push_cast; ring
    rw [hd_cast]
    set K := (k : ℝ)
    have h_sq : (1 : ℝ) + 25 * K² * (25 * K²) ≤ (25 * K² + 1)² := by
      nlinarith [sq_nonneg K]
    have h_log_pow : Real.log ((25 * K² + 1)²) = 2 * Real.log (25 * K² + 1) := by
      rw [Real.log_pow]
      ring
    have h_log_bound : Real.log (1 + 25 * K² * (25 * K²)) ≤
      2 * Real.log (25 * K² + 1) :=
      le_of_le_of_eq (Real.log_le_log (by positivity) h_sq) h_log_pow
    have h_log_sqrt : Real.log (25 * K² + 1) ≤ 2 * √(25 * K² + 1) := by
      have h := Real.log_le_rpow_div (x := 25 * K² + 1) (ε := 1/2)
        (by positivity) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at h
      linarith
    have h_sqrt_bound : √(25 * K² + 1) ≤ 5 * K + 1 := by
      rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ 5 * K + 1)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h_denom_bound : 1 + Real.log (1 + 25 * K² * (25 * K²)) ≤ 20 * K + 5 := by
      linarith
    have h_denom_pos : (0 : ℝ) < 1 + Real.log (1 + 25 * K² * (25 * K²)) := by
      have : (0 : ℝ) ≤ Real.log (1 + 25 * K² * (25 * K²)) :=
        Real.log_nonneg (by nlinarith)
      linarith
    have h_ratio : K ≤ 25 * K² / (20 * K + 5) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 20 * K + 5)]
      nlinarith [sq_nonneg K, sq_nonneg (K - 1)]
    calc
      _ ≤ 25 * K² / (20 * K + 5) := h_ratio
      _ ≤ 25 * K² / (1 + Real.log (1 + 25 * K² * (25 * K²))) := by
        apply div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 25 * K²)
          h_denom_pos h_denom_bound

/--
[length_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.DirectedWalk.length_cast
  {G : Digraph V}
  {u v u' v' : V}
  {p : DirectedWalk G u v}
-- given
  (hu : u = u')
  (hv : v = v') :
-- imply
  (p.cast hu hv).length = p.length :=
  main hu hv

/--
[consWalk_length](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.consWalk_length
  {G : Digraph V}
  {seq : ℕ → V}
  {m : ℕ}
-- given
  (hadj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1))) :
-- imply
  (consWalk G seq hadj m).length = m :=
  consWalk_length_path hadj

/--
[mem_consWalk_support](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.mem_consWalk_support
  {G : Digraph V}
  {seq : ℕ → V}
  {m : ℕ}
  {v : V}
-- given
  (hadj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1))) :
-- imply
  v ∈ (consWalk G seq hadj m).support ↔ ∃ i, i ≤ m ∧ v = seq i :=
  mem_consWalk_support_path hadj

/--
[consWalk_support_nodup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.consWalk_support_nodup
  {G : Digraph V}
  {seq : ℕ → V}
  {m : ℕ}
-- given
  (hadj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1)))
  (hinj : ∀ i j, i ≤ m → j ≤ m → seq i = seq j → i = j) :
-- imply
  (consWalk G seq hadj m).support.Nodup :=
  consWalk_support_nodup_path hadj hinj

/--
[consWalk_tail_nodup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.consWalk_tail_nodup
  {G : Digraph V}
  {seq : ℕ → V}
  {m : ℕ}
-- given
  (hadj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1)))
  (hm : 0 < m)
  (hinj : ∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → seq i = seq j → i = j) :
-- imply
  (consWalk G seq hadj m).support.tail.Nodup :=
  consWalk_tail_nodup_path hadj hm hinj

/--
[DirectedWalk.support_cast](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.DirectedWalk.support_cast
  {u v u' v' : V}
  {G : Digraph V}
  {p : DirectedWalk G u v}
-- given
  (hu : u = u')
  (hv : v = v') :
-- imply
  (p.cast hu hv).support = p.support :=
  support_cast_path hu hv

/--
[cycle_of_successor_labeling](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.cycle_of_successor_labeling
  {G : Digraph V}
  [Fintype V]
  [DecidableRel G.Adj]
  [DecidableEq V]
  [Nonempty V]
  {k : ℕ}
  [NeZero k]
  {f : V → ZMod k}
-- given
  (hf : IsSuccessorLabeling G k f) :
-- imply
  HasDirectedCycleDivisibleBy G k :=
  cycle_of_successor_labeling_path hf

/--
[exists_nat_le_div_one_add_log](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter6/DirectedCycles.lean)
-/
public abbrev DirectedCycles.exists_nat_le_div_one_add_log
  {k : ℕ}
-- given
  (hk : k ≥ 1) :
-- imply
  ∃ d : ℕ, d ≥ 1 ∧ (k : ℝ) ≤ (d : ℝ) / (1 + Real.log (1 + (d : ℝ) * (d : ℝ))) :=
  exists_nat_le_div_one_add_log_path hk


-- created on 2026-10-23
-- updated on 2026-12-18
