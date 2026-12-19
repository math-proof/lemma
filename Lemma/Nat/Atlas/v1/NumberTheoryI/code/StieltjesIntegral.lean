module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.StieltjesIntegral.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open RiemannStieltjes


/--
[taggedPartitionOfPartition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma main
  {a b : ℝ}
  {P : IntervalPartition a b} :
-- imply
  ∃ PT : TaggedPartition a b, PT.toIntervalPartition = P :=
-- proof
  ⟨(⟨P,
      fun k => P.pts ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩,
      fun k => ⟨le_refl _, le_of_lt (P.strict_mono (Fin.mk_lt_mk.mpr (by omega)))⟩⟩ :
      TaggedPartition a b),
    rfl⟩

/--
[IntervalPartition.pts_mem_Icc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma pts_mem_Icc_path
  {a b : ℝ}
  {P : IntervalPartition a b}
-- given
  (i : Fin (P.n + 1)) :
-- imply
  P.pts i ∈ Set.Icc a b := by
-- proof
  constructor
  ·
    calc
      _ = P.pts ⟨0, Nat.zero_lt_succ P.n⟩ := P.first.symm
      _ ≤ P.pts i := P.strict_mono.monotone i.zero_le
  ·
    calc
      _ ≤ P.pts ⟨P.n, Nat.lt_succ_iff.mpr le_rfl⟩ := P.strict_mono.monotone i.le_last
      _ = b := P.last

/--
[commonRefinement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma commonRefinement_path
  {a b : ℝ}
  {P Q : IntervalPartition a b} :
-- imply
  ∃ R : IntervalPartition a b, R.IsRefinementOf P ∧ R.IsRefinementOf Q := by
-- proof
  set S := P.pointSet ∪ Q.pointSet
  have ha_mem : a ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
    ⟨⟨0, Nat.zero_lt_succ _⟩, Finset.mem_univ _, P.first⟩))
  have hb_mem : b ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
    ⟨⟨P.n, Nat.lt_succ_iff.mpr le_rfl⟩, Finset.mem_univ _, P.last⟩))
  have hab : a ≠ b := by
    apply ne_of_lt
    calc
      _ = P.pts ⟨0, Nat.zero_lt_succ P.n⟩ := P.first.symm
      _ < P.pts ⟨P.n, Nat.lt_succ_iff.mpr le_rfl⟩ := P.strict_mono (Fin.mk_lt_mk.mpr P.hn)
      _ = b := P.last
  have hcard : 2 ≤ S.card := calc
    _ = ({a, b} : Finset ℝ).card := by simp [hab]
    _ ≤ S.card := by
      refine Finset.card_le_card ?_
      intro x hx
      simp at hx
      obtain rfl | rfl := hx <;> assumption
  set m := S.card - 1
  have hm_pos : 0 < m := by omega
  have hcard_eq : S.card = m + 1 := by omega
  let φ := S.orderEmbOfFin hcard_eq
  have hmin : S.min' ⟨a, ha_mem⟩ = a := by
    apply le_antisymm
    · exact Finset.min'_le _ _ ha_mem
    ·
      apply Finset.le_min'
      intro x hx
      obtain h | h := Finset.mem_union.mp hx
      ·
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (pts_mem_Icc_path (P := P) i).1
      ·
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (pts_mem_Icc_path (P := Q) i).1
  have hmax : S.max' ⟨a, ha_mem⟩ = b := by
    apply le_antisymm
    ·
      apply Finset.max'_le
      intro x hx
      obtain h | h := Finset.mem_union.mp hx
      ·
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (pts_mem_Icc_path (P := P) i).2
      ·
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact (pts_mem_Icc_path (P := Q) i).2
    · exact Finset.le_max' _ _ hb_mem
  have hφ_first : φ ⟨0, Nat.zero_lt_succ m⟩ = a := by
    rw [show φ = S.orderEmbOfFin hcard_eq from rfl,
      Finset.orderEmbOfFin_zero hcard_eq (by omega), hmin]
  have hφ_last : φ ⟨m, Nat.lt_succ_iff.mpr le_rfl⟩ = b := by
    have hfin : (⟨m, Nat.lt_succ_iff.mpr le_rfl⟩ : Fin (m + 1)) = ⟨m + 1 - 1, by omega⟩ := by
      simp
    rw [show φ = S.orderEmbOfFin hcard_eq from rfl, hfin,
      Finset.orderEmbOfFin_last hcard_eq (by omega), hmax]
  refine ⟨{
    n := m
    hn := hm_pos
    pts := φ
    first := hφ_first
    last := hφ_last
    strict_mono := φ.strictMono
  }, ?_, ?_⟩
  ·
    intro j
    have : P.pts j ∈ Set.range φ := by
      rw [Finset.range_orderEmbOfFin S hcard_eq]
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩
  ·
    intro j
    have : Q.pts j ∈ Set.range φ := by
      rw [Finset.range_orderEmbOfFin S hcard_eq]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi⟩

/--
[hasStieltjesIntegral_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma hasStieltjesIntegral_unique_path
  [NormedField 𝕜]
  {a b : ℝ}
  {f g : ℝ → 𝕜}
  {S₁ S₂ : 𝕜}
-- given
  (h₀ : HasStieltjesIntegral f g a b S₁)
  (h₁ : HasStieltjesIntegral f g a b S₂) :
-- imply
  S₁ = S₂ := by
-- proof
  by_contra h
  have hne : 0 < ‖S₁ - S₂‖ := by
    rw [norm_pos_iff]; exact sub_ne_zero.mpr h
  have hε : (0 : ℝ) < ‖S₁ - S₂‖ / 2 := by linarith
  obtain ⟨P₁, hP₁⟩ := h₀ (‖S₁ - S₂‖ / 2) hε
  obtain ⟨P₂, hP₂⟩ := h₁ (‖S₁ - S₂‖ / 2) hε
  obtain ⟨R, hR₁, hR₂⟩ := commonRefinement_path (P := P₁) (Q := P₂)
  obtain ⟨PT, hPT⟩ := main (P := R)
  have h₁' := hP₁ PT (by rwa [hPT])
  have h₂' := hP₂ PT (by rwa [hPT])
  have key : ‖S₁ - S₂‖ ≤ ‖stieltjesSum PT f g - S₁‖ + ‖stieltjesSum PT f g - S₂‖ := calc
    _ = ‖S₁ - stieltjesSum PT f g + (stieltjesSum PT f g - S₂)‖ := by ring_nf
    _ ≤ ‖S₁ - stieltjesSum PT f g‖ + ‖stieltjesSum PT f g - S₂‖ := norm_add_le _ _
    _ = ‖stieltjesSum PT f g - S₁‖ + ‖stieltjesSum PT f g - S₂‖ := by rw [norm_sub_rev]
  linarith

/--
[stieltjesIntegral_spec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma stieltjesIntegral_spec_path
  [NormedField 𝕜]
  {a b : ℝ}
  {f g : ℝ → 𝕜}
-- given
  (h : StieltjesIntegrable f g a b) :
-- imply
  HasStieltjesIntegral f g a b (stieltjesIntegral f g a b) := by
-- proof
  unfold stieltjesIntegral
  simpa only [dite_eq_left h] using h.choose_spec

/--
[IsRefinementOf.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma trans_path
  {a b : ℝ}
  {P Q R : IntervalPartition a b}
-- given
  (h : P.IsRefinementOf Q)
  (h' : Q.IsRefinementOf R) :
-- imply
  P.IsRefinementOf R := by
-- proof
  intro j
  obtain ⟨i, hi⟩ := h' j
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, by rw [hk, hi]⟩

/--
[IsRefinementOf.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma refl_path
  {a b : ℝ}
  {P : IntervalPartition a b} :
-- imply
  P.IsRefinementOf P :=
-- proof
  fun j => ⟨j, rfl⟩

/--
[cumRefine_refines_prev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma cumRefine_refines_prev_path
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R) :
-- imply
  (cumRefine P h (n + 1)).IsRefinementOf (cumRefine P h n) :=
-- proof
  (h (cumRefine P h n) (P (n + 1))).choose_spec.1

/--
[cumRefine_refines_P](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma cumRefine_refines_P_path
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R) :
-- imply
  (cumRefine P h (n + 1)).IsRefinementOf (P (n + 1)) :=
-- proof
  (h (cumRefine P h n) (P (n + 1))).choose_spec.2

/--
[cumRefine_refines_P_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma cumRefine_refines_P_le_path
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n k : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R)
  (h' : k ≤ n) :
-- imply
  (cumRefine P h n).IsRefinementOf (P k) := by
-- proof
  induction n with
  | zero =>
    have : k = 0 := Nat.le_zero.mp h'
    subst this
    exact refl_path
  | succ n ih =>
    obtain rfl | hlt := Nat.eq_or_lt_of_le h'
    · exact cumRefine_refines_P_path h
    · exact trans_path (cumRefine_refines_prev_path h) (ih (Nat.lt_succ_iff.mp hlt))

/--
[integrable_of_cauchy](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma integrable_of_cauchy_path
  {a b : ℝ}
  {f g : ℝ → ℝ}
-- given
  (h : ∀ ε > 0, ∃ P : IntervalPartition a b, ∀ PT₁ PT₂ : TaggedPartition a b, PT₁.toIntervalPartition.IsRefinementOf P → PT₂.toIntervalPartition.IsRefinementOf P → ‖stieltjesSum PT₁ f g - stieltjesSum PT₂ f g‖ < ε) :
-- imply
  StieltjesIntegrable f g a b := by
-- proof
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / (↑n + 1) := fun n => by positivity
  choose P_seq hP_seq using fun n => h (1 / (↑n + 1)) (hε n)
  let Q := cumRefine P_seq (fun P Q => commonRefinement_path (P := P) (Q := Q))
  choose PT_seq hPT_seq using fun n => main (P := Q n)
  set s := fun n => stieltjesSum (PT_seq n) f g
  have hs_cauchy : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hN_pos : (0 : ℝ) < ↑N + 1 := by positivity
    have h_bound : 1 / (↑N + 1) < ε := by
      rw [div_lt_iff₀ hN_pos]
      calc
        _ = ε * (1 / ε) := by field_simp
        _ < ε * (↑N + 1) := by nlinarith
    have hm_ref : (PT_seq m).toIntervalPartition.IsRefinementOf (P_seq N) := by
      rw [hPT_seq m]
      exact cumRefine_refines_P_le_path (fun P Q => commonRefinement_path (P := P) (Q := Q)) hm
    have hn_ref : (PT_seq n).toIntervalPartition.IsRefinementOf (P_seq N) := by
      rw [hPT_seq n]
      exact cumRefine_refines_P_le_path (fun P Q => commonRefinement_path (P := P) (Q := Q)) hn
    calc
      _ = ‖s m - s n‖ := by rw [Real.dist_eq, Real.norm_eq_abs]
      _ = ‖stieltjesSum (PT_seq m) f g - stieltjesSum (PT_seq n) f g‖ := rfl
      _ < 1 / (↑N + 1) := hP_seq N _ _ hm_ref hn_ref
      _ < ε := h_bound
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hs_cauchy
  refine ⟨S, fun ε hε => ?_⟩
  have hε_half : (0 : ℝ) < ε / 2 := by linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / ε)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hS) (ε / 2) hε_half
  set N := max N₁ N₂
  refine ⟨Q N, fun PT hPT => ?_⟩
  have hN₁_le : N₁ ≤ N := le_max_left _ _
  have hN₂_le : N₂ ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < ↑N₁ + 1 := by positivity
  have h1 : 1 / (↑N₁ + 1) < ε / 2 := by
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hε).mp hN₁
    nlinarith
  have hPT_ref_N : PT.toIntervalPartition.IsRefinementOf (P_seq N₁) :=
    trans_path hPT (cumRefine_refines_P_le_path (fun P Q => commonRefinement_path (P := P) (Q := Q)) hN₁_le)
  have hPTN_ref : (PT_seq N).toIntervalPartition.IsRefinementOf (P_seq N₁) := by
    rw [hPT_seq N]
    exact cumRefine_refines_P_le_path (fun P Q => commonRefinement_path (P := P) (Q := Q)) hN₁_le
  have h_sum_close : ‖stieltjesSum PT f g - s N‖ < ε / 2 := calc
    _ = ‖stieltjesSum PT f g - stieltjesSum (PT_seq N) f g‖ := rfl
    _ < 1 / (↑N₁ + 1) := hP_seq N₁ _ _ hPT_ref_N hPTN_ref
    _ < ε / 2 := h1
  have h_seq_close : ‖s N - S‖ < ε / 2 := by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact hN₂ N hN₂_le
  calc
    _ = ‖stieltjesSum PT f g - s N + (s N - S)‖ := by ring_nf
    _ ≤ ‖stieltjesSum PT f g - s N‖ + ‖s N - S‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h_sum_close h_seq_close
    _ = ε := by ring

/--
[fin_sum_telescope](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
@[path]
private lemma fin_sum_telescope_path
  {n : ℕ}
  {g : Fin (n + 1) → ℝ} :
-- imply
  ∑ i : Fin n, (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) = g ⟨n, by omega⟩ - g ⟨0, by omega⟩ := by
-- proof
  set h : ℕ → ℝ := fun i => g ⟨min i n, by omega⟩
  have hconv : ∀ i : Fin n,
    g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩ = h (i.val + 1) - h i.val := by
    intro i
    simp only [h, min_eq_left (by omega : i.val ≤ n),
      min_eq_left (by omega : i.val + 1 ≤ n)]
  simp_rw [hconv]
  have hconv2 : (∑ i : Fin n, (h (i.val + 1) - h i.val)) =
    ∑ i < n, (h (i + 1) - h i) := by
    rw [Finset.sum_fin_eq_sum_range]
    simp only [Nat.Iio_eq_range]
    apply Finset.sum_congr rfl
    intro i hi; rw [dite_eq_left (Finset.mem_range.mp hi)]
  rw [hconv2]
  simp only [Nat.Iio_eq_range]
  rw [Finset.sum_range_sub]
  simp only [h, min_self, Nat.zero_min]

/--
[taggedPartitionOfPartition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.taggedPartitionOfPartition
  {a b : ℝ}
  {P : IntervalPartition a b} :
-- imply
  ∃ PT : TaggedPartition a b, PT.toIntervalPartition = P :=
-- proof
  main

/--
[IntervalPartition.pts_mem_Icc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.IntervalPartition.pts_mem_Icc
  {a b : ℝ}
  {P : IntervalPartition a b}
-- given
  (i : Fin (P.n + 1)) :
-- imply
  P.pts i ∈ Set.Icc a b :=
-- proof
  pts_mem_Icc_path (P := P) i

/--
[commonRefinement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.commonRefinement
  {a b : ℝ}
  {P Q : IntervalPartition a b} :
-- imply
  ∃ R : IntervalPartition a b, R.IsRefinementOf P ∧ R.IsRefinementOf Q :=
-- proof
  commonRefinement_path

/--
[hasStieltjesIntegral_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.hasStieltjesIntegral_unique
  [NormedField 𝕜]
  {a b : ℝ}
  {f g : ℝ → 𝕜}
  {S₁ S₂ : 𝕜}
-- given
  (h₀ : HasStieltjesIntegral f g a b S₁)
  (h₁ : HasStieltjesIntegral f g a b S₂) :
-- imply
  S₁ = S₂ :=
-- proof
  hasStieltjesIntegral_unique_path h₀ h₁

/--
[stieltjesIntegral_spec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.stieltjesIntegral_spec
  [NormedField 𝕜]
  {a b : ℝ}
  {f g : ℝ → 𝕜}
-- given
  (h : StieltjesIntegrable f g a b) :
-- imply
  HasStieltjesIntegral f g a b (stieltjesIntegral f g a b) :=
-- proof
  stieltjesIntegral_spec_path h

/--
[IsRefinementOf.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.IsRefinementOf.trans
  {a b : ℝ}
  {P Q R : IntervalPartition a b}
-- given
  (h : P.IsRefinementOf Q)
  (h' : Q.IsRefinementOf R) :
-- imply
  P.IsRefinementOf R :=
-- proof
  trans_path h h'

/--
[IsRefinementOf.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.IsRefinementOf.refl
  {a b : ℝ}
  {P : IntervalPartition a b} :
-- imply
  P.IsRefinementOf P :=
-- proof
  refl_path

/--
[cumRefine_refines_prev](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.cumRefine_refines_prev
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R) :
-- imply
  (cumRefine P h (n + 1)).IsRefinementOf (cumRefine P h n) :=
-- proof
  cumRefine_refines_prev_path h

/--
[cumRefine_refines_P](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.cumRefine_refines_P
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R) :
-- imply
  (cumRefine P h (n + 1)).IsRefinementOf (P (n + 1)) :=
-- proof
  cumRefine_refines_P_path h

/--
[cumRefine_refines_P_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.cumRefine_refines_P_le
  {a b : ℝ}
  {P : ℕ → IntervalPartition a b}
  {n k : ℕ}
-- given
  (h : ∀ Q R : IntervalPartition a b, ∃ S : IntervalPartition a b, S.IsRefinementOf Q ∧ S.IsRefinementOf R)
  (h' : k ≤ n) :
-- imply
  (cumRefine P h n).IsRefinementOf (P k) :=
-- proof
  cumRefine_refines_P_le_path h h'

/--
[integrable_of_cauchy](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.integrable_of_cauchy
  {a b : ℝ}
  {f g : ℝ → ℝ}
-- given
  (h : ∀ ε > 0, ∃ P : IntervalPartition a b, ∀ PT₁ PT₂ : TaggedPartition a b, PT₁.toIntervalPartition.IsRefinementOf P → PT₂.toIntervalPartition.IsRefinementOf P → ‖stieltjesSum PT₁ f g - stieltjesSum PT₂ f g‖ < ε) :
-- imply
  StieltjesIntegrable f g a b :=
-- proof
  integrable_of_cauchy_path h

/--
[fin_sum_telescope](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/StieltjesIntegral.lean)
-/
public abbrev RiemannStieltjes.fin_sum_telescope
  {_ : ℝ}
  {_ : ℝ}
  {n : ℕ}
  {g : Fin (n + 1) → ℝ} :
-- imply
  ∑ i : Fin n, (g ⟨i.val + 1, by omega⟩ - g ⟨i.val, by omega⟩) = g ⟨n, by omega⟩ - g ⟨0, by omega⟩ :=
-- proof
  fin_sum_telescope_path


-- created on 2026-10-23
-- updated on 2026-12-19
