module
public import Mathlib
public import Abbrev.Analysis.Section_6_3
public import Theorem.Analysis.Section_6_4.Part2
public import Abbrev.Sequence.Prop.EReal
public import Abbrev.Analysis.Section_7_4
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity


public section

/-!
# Analysis I, Section 7.5: The root and ratio tests

I have attempted to make the translation as faithful a paraphrasing as possible of the original text.  When there is a choice between a more idiomatic Lean solution and a more faithful translation, I have generally chosen the latter.  In particular, there will be places where the Lean code could be "golfed" to be more elegant and idiomatic, but I have consciously avoided doing so.

Main constructions and results of this section:

- The root and ratio tests/

A point that is only implicitly stated in the text is that for the root and ratio tests, the lim inf and lim sup should be interpreted within the extended reals.  The Lean formalizations below make this point more explicit.

-/
namespace Chapter7

open Filter Real EReal

theorem Series.diverges_of_nodecay {s : Series} (h : ¬ Tendsto s.seq atTop (nhds 0)) :
    s.diverges := by
  rintro ⟨L, hL⟩
  apply h
  change Tendsto s.partial atTop (nhds L) at hL
  have ht : Tendsto (fun n : ℤ => n - 1) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b+1)).mono (by intros; omega)
  have hd := hL.sub (hL.comp ht)
  rw [_root_.sub_self] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop s.m] with n hn
  have hp := s.partial_succ (N := n-1) (by omega)
  rw [_root_.sub_add_cancel] at hp
  exact sub_eq_of_eq_add' hp

theorem Series.converges_geom_iff (x : ℝ) : (fun n ↦ x ^ n : Series).converges ↔ |x| < 1 := by
  constructor
  · intro hc
    have ht : Tendsto (fun n : ℕ => x ^ n : Series).seq atTop (nhds 0) :=
      of_not_not fun h => diverges_of_nodecay h hc
    have hp : Tendsto (fun n : ℕ => x ^ n) atTop (nhds 0) := by
      simpa [Function.comp_def] using ht.comp tendsto_natCast_atTop_atTop
    simpa using hp
  · intro hx
    exact ⟨_, (nat_convergesTo_iff _ _).mpr
      (hasSum_geometric_of_abs_lt_one hx).tendsto_sum_nat⟩

theorem Series.converges_from (s : Series) (k : ℕ) :
    s.converges ↔ (s.from (s.m+k)).converges := by
  have he : ∀ᶠ n : ℤ in atTop,
      s.partial n = s.partial (s.m+k-1) + (s.from (s.m+k)).partial n := by
    filter_upwards [eventually_ge_atTop (s.m+k-1)] with n hn
    induction n, hn using Int.leInduction with
    | base => rw [partial_of_lt (s := s.from (s.m+k)) (by simp), add_zero]
    | succ n hn ih =>
      rw [s.partial_succ (by omega), (s.from (s.m+k)).partial_succ (by simp; omega), ih, add_assoc]
      simp [show s.m + k ≤ n + 1 by omega]
  constructor
  · rintro ⟨L, hL⟩
    change Tendsto s.partial atTop (nhds L) at hL
    refine ⟨_, (hL.sub_const (s.partial (s.m+k-1))).congr' ?_⟩
    exact he.mono fun _ h => sub_eq_of_eq_add' h
  · rintro ⟨L, hL⟩
    change Tendsto (s.from (s.m+k)).partial atTop (nhds L) at hL
    exact ⟨_, (hL.const_add (s.partial (s.m+k-1))).congr' (he.mono fun _ h => h.symm)⟩

private theorem Series.absConverges_of_le {s t : Series} (hm : s.m = t.m)
    (hcomp : ∀ n ≥ s.m, |s.seq n| ≤ t.seq n) (hconv : t.converges) : s.absConverges := by
  have ht : t.nonneg := by
    intro n
    by_cases hn : n ≥ s.m
    · exact (abs_nonneg _).trans (hcomp n hn)
    · rw [t.vanish n (by omega)]
  apply (converges_of_nonneg_iff (s := s.abs) (by intro n; simp; split <;> simp)).mpr
  refine ⟨t.sum, fun N => le_trans ?_ (partial_le_sum_of_nonneg ht hconv N)⟩
  simp only [Series.partial, ← hm]
  apply Finset.sum_le_sum
  intro n hn
  have h := (Finset.mem_Icc.mp hn).1
  simpa [h] using hcomp n h

/-- Theorem 7.5.1(a) (Root test).  A technical condition is needed to ensure the limsup is finite. -/
theorem Series.root_test_pos {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) < 1) : s.absConverges := by
    -- This proof is written to follow the structure of the original text.
    set α':EReal := atTop.limsup (fun n ↦ ↑(|s.seq n|^(1/(n:ℝ)):ℝ))
    have hpos : 0 ≤ α' := by
      apply le_limsup_of_frequently_le (Frequently.of_forall _) (by isBoundedDefault)
      intros; positivity
    set α := α'.toReal
    have hαα' : α' = α := by
      symm; apply coe_toReal
      . contrapose! h; simp [h]
      contrapose! hpos; simp [hpos]
    rw [hαα'] at h hpos; norm_cast at h hpos
    set ε := (1-α)/2
    have hε : 0 < ε := by simp [ε]; linarith
    have hε' : α' < (α+ε:ℝ) := by rw [hαα', EReal.coe_lt_coe_iff]; linarith
    have hα : α + ε < 1 := by simp [ε]; linarith
    have hα' : 0 < α + ε := by linarith
    have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
    rw [eventually_atTop] at this
    choose N' hN using this; set N := max N' (max s.m 1)
    have (n:ℤ) (hn: n ≥ N) : |s.seq n| ≤ (α + ε)^n := by
      have : n ≥ N' := by omega
      have npos : 0 < n := by omega
      specialize hN n this
      rw [EReal.coe_lt_coe_iff] at hN
      calc
        _ = (|s.seq n|^(1/(n:ℝ)))^n := by
          rw [←rpow_intCast, ←rpow_mul (by positivity)]
          symm; convert rpow_one _; field_simp
        _ ≤ _ := by
          convert pow_le_pow_left₀ (by positivity) (le_of_lt hN) n.toNat
          all_goals convert zpow_natCast _ _; omega
    set k := (N - s.m).toNat
    have hNk : N = s.m + k := by omega
    have hgeom : (fun n ↦ (α+ε) ^ n : Series).converges := by
      simp [converges_geom_iff, abs_of_pos hα', hα]
    rw [converges_from _ N.toNat] at hgeom
    have : (s.from N).absConverges := by
      apply absConverges_of_le _ _ hgeom
      . simp; omega
      intro n hn; simp at hn
      have hn' : n ≥ 0 := by omega
      simp [hn.1, hn.2, hn']
      convert this n hn.2; symm; convert zpow_natCast _ _; omega
    unfold absConverges at this ⊢
    rw [converges_from _ k]; convert this; simp; refine ⟨ by omega, ?_ ⟩
    ext n
    by_cases hnm : n ≥ s.m <;> simp [hnm]
    by_cases hn: n ≥ N <;> simp [hn] <;> grind

/-- Theorem 7.5.1(b) (Root test) -/
theorem Series.root_test_neg {s : Series}
  (h : atTop.limsup (fun n ↦ ((|s.seq n|^(1/(n:ℝ)):ℝ):EReal)) > 1) : s.diverges := by
    -- This proof is written to follow the structure of the original text.
    apply frequently_lt_of_lt_limsup (by isBoundedDefault) at h
    apply diverges_of_nodecay
    by_contra this; rw [LinearOrderedAddCommGroup.tendsto_nhds] at this; specialize this 1 (by positivity)
    choose n hn hs hs' using (h.and_eventually this).forall_exists_of_atTop 1
    simp at hs'; replace hs' := rpow_lt_one ?_ hs' (?_:0 < 1/(n:ℝ)) <;> try positivity
    rw [show (1:EReal) = (1:ℝ) by simp, EReal.coe_lt_coe_iff] at hs
    linarith

/-- Lemma 7.5.2 / Exercise 7.5.1 -/
theorem Series.ratio_ineq {c:ℤ → ℝ} (m:ℤ) (hpos: ∀ n ≥ m, c n > 0) :
  atTop.liminf (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) ≤
    atTop.liminf (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.liminf (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑((c n)^(1/(n:ℝ)):ℝ))
  ∧ atTop.limsup (fun n ↦ (((c n)^(1/(n:ℝ)):ℝ):EReal)) ≤
    atTop.limsup (fun n ↦ ↑(c (n+1) / c n:ℝ))
    := by
  -- This proof is written to follow the structure of the original text.
  refine ⟨ ?_, liminf_le_limsup ?_ ?_, ?_ ⟩ <;> try isBoundedDefault
  · apply le_of_forall_lt_imp_le_of_dense
    intro y hy
    by_cases h : y ≤ 0
    · apply h.trans
      apply le_liminf_of_le <;> try isBoundedDefault
      filter_upwards [eventually_ge_atTop m] with n hn
      have := hpos n hn
      positivity
    have heq : y = y.toReal := (coe_toReal (ne_top_of_lt hy)
      (ne_of_gt (lt_of_le_of_lt bot_le (lt_of_not_ge h)))).symm
    rw [heq] at hy ⊢
    have hp : 0 < y.toReal := by
      have hh := lt_of_not_ge h
      rw [heq] at hh
      exact_mod_cast hh
    obtain ⟨k, hk⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hy (by isBoundedDefault))
    let N := max k (max m 1)
    let A := c N * y.toReal ^ (-N)
    have hA : 0 < A := by
      have := hpos N (by omega)
      unfold A
      positivity
    have bound (n : ℤ) (hn : N ≤ n) : A * y.toReal ^ n ≤ c n := by
      induction n, hn using Int.leInduction with
      | base => simp [A, mul_assoc, zpow_neg, inv_mul_cancel₀ (show y.toReal ^ N ≠ 0 by positivity)]
      | succ n hn ih =>
        rw [zpow_add₀ hp.ne', zpow_one, ← mul_assoc, mul_comm]
        exact (mul_le_mul_of_nonneg_left ih hp.le).trans
          ((le_div_iff₀ (hpos n (by omega))).mp (EReal.coe_lt_coe_iff.mp (hk n (by omega))).le)
    have h1 : Tendsto (fun n : ℤ => (n:ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
    have ht : Tendsto (fun n : ℤ => A ^ (1 / (n:ℝ)) * y.toReal) atTop (nhds y.toReal) := by
      simpa [Function.comp_def] using
        (((continuous_const_rpow (a := A) hA.ne').tendsto 0).comp h1).mul_const y.toReal
    rw [← ((continuous_coe_real_ereal.tendsto _).comp ht).liminf_eq]
    apply liminf_le_liminf <;> try isBoundedDefault
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : 0 < n := by omega
    change ((A ^ (1 / (n:ℝ)) * y.toReal : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff]
    refine le_trans (le_of_eq ?_) (rpow_le_rpow (by positivity) (bound n hn) (by positivity))
    rw [mul_rpow hA.le (by positivity), ← rpow_intCast, ← rpow_mul hp.le,
      mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0), rpow_one]
  set L' := limsup (fun n ↦ ((c (n+1) / c n:ℝ):EReal)) .atTop
  by_cases hL : L' = ⊤; · rw [hL]; exact le_top
  have hL'pos : 0 ≤ L' := by
    apply le_limsup_of_frequently_le'
    rw [frequently_atTop]
    intro N; use max N m, by omega
    have hpos1 := hpos (max N m) (by omega)
    have hpos2 := hpos ((max N m)+1) (by omega)
    positivity
  have why : L' ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hL'pos)
  set L := L'.toReal
  have hL' : L' = L := (coe_toReal hL why).symm
  have hLpos : 0 ≤ L := by rw [hL'] at hL'pos; norm_cast at hL'pos
  apply le_of_forall_gt_imp_ge_of_dense
  intro y hy
  by_cases hy' : y = ⊤; · simp [hy']
  have : y = y.toReal := by symm; apply coe_toReal hy'; contrapose! hy; simp [hy]
  rw [this, hL', EReal.coe_lt_coe_iff] at hy
  set ε := y.toReal - L
  have hε : 0 < ε := by grind
  replace this : y = (L+ε:ℝ) := by convert this; simp [ε]
  rw [this]
  have hε' : L' < (L+ε:ℝ) := by rw [hL', EReal.coe_lt_coe_iff]; linarith
  have := eventually_lt_of_limsup_lt hε' (by isBoundedDefault)
  rw [eventually_atTop] at this; choose N' hN using this
  set N := max N' (max m 1)
  have hratio (n:ℤ) (hn: n ≥ N) : c (n+1) / c n ≤ (L + ε) := by
    have : n ≥ N' := by omega
    have npos : 0 < n := by omega
    specialize hN n this; norm_cast at hN; order
  set A := c N * (L+ε)^(-N)
  have hA : 0 < A := by specialize hpos N (by omega); positivity
  have why2 (n:ℤ) (hn: n ≥ N) : c n ≤ A * (L+ε)^n := by
    have he : 0 < L + ε := by positivity
    induction n, hn using Int.leInduction with
    | base => simp [A, mul_assoc, zpow_neg, inv_mul_cancel₀ (show (L+ε) ^ N ≠ 0 by positivity)]
    | succ n hn ih =>
      rw [zpow_add₀ he.ne', zpow_one, ← mul_assoc]
      exact ((div_le_iff₀ (hpos n (by omega))).mp (hratio n hn)).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ih he.le)
  have why2_root (n:ℤ) (hn: n ≥ N) : (((c n)^(1/(n:ℝ)):ℝ):EReal) ≤ (A^(1/(n:ℝ)) * (L+ε):ℝ) := by
    rw [EReal.coe_le_coe_iff]
    have hn' : n > 0 := by omega
    calc
      _ ≤ (A * (L+ε)^n)^(1/(n:ℝ)) := by
        apply_rules [rpow_le_rpow, le_of_lt (hpos n _)]; omega; positivity
      _ = A^(1/(n:ℝ)) * ((L+ε)^n)^(1/(n:ℝ)) := mul_rpow (by positivity) (by positivity)
      _ = _ := by
        congr
        rw [←rpow_intCast, ←rpow_mul (by positivity)]
        convert rpow_one _
        field_simp
  calc
    _ ≤ atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)) * (L+ε):ℝ):EReal)) := by
      apply limsup_le_limsup <;> try isBoundedDefault
      rw [eventually_atTop]
      use N
    _ ≤ (atTop.limsup (fun n:ℤ ↦ ((A^(1/(n:ℝ)):ℝ):EReal))) * (atTop.limsup (fun n:ℤ ↦ ((L+ε:ℝ):EReal))) := by
      convert EReal.limsup_mul_le _ _ _ _ with n
      . rfl
      . apply Frequently.of_forall; intros; positivity
      . apply Eventually.of_forall; simp; positivity
      . simp [-coe_add]
      simp [-coe_add]; grind
    _ = (L+ε:ℝ) := by
      simp; convert one_mul _
      apply Tendsto.limsup_eq
      have h1 : Tendsto (fun n:ℤ ↦ (n:ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_intCast_atTop_atTop
      have h2 : Tendsto (fun n:ℤ ↦ A ^ (n:ℝ)⁻¹) atTop (nhds 1) := by
        have := ((continuous_const_rpow (a := A) (by positivity)).tendsto 0).comp h1
        simpa [Function.comp_def] using this
      have h3 : Tendsto (fun n:ℤ ↦ ((A ^ (n:ℝ)⁻¹ : ℝ) : EReal)) atTop (nhds ((1:ℝ):EReal)) :=
        (continuous_coe_real_ereal.tendsto 1).comp h2
      simpa using h3
/-- Corollary 7.5.3 (Ratio test, convergence). -/
theorem Series.ratio_test_pos {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.limsup (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) < 1) : s.absConverges := by
    apply Series.root_test_pos (lt_of_le_of_lt _ h)
    convert (ratio_ineq s.m _).2.2
    convert hnon using 1 with n
    simp

/-- Corollary 7.5.3 (Ratio test, divergence). -/
theorem Series.ratio_test_neg {s : Series} (hnon: ∀ n ≥ s.m, s.seq n ≠ 0)
  (h : atTop.liminf (fun n ↦ ((|s.seq (n+1)| / |s.seq n|:ℝ):EReal)) > 1) : s.diverges := by
    apply Series.root_test_neg (lt_of_lt_of_le h _)
    convert (ratio_ineq s.m _).1.trans (ratio_ineq s.m _).2.1 with n; rfl
    all_goals convert hnon using 1 with n; simp

end Chapter7
