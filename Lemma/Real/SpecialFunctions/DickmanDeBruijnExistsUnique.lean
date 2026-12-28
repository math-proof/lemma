import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.Analysis.SpecialFunctions.DickmanDeBruijn
import Lemma.Real.DickmanDeBruijn
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorem.Analysis.SpecialFunctions.DickmanDeBruijnExistsUnique
import Def.Real.Real
open Real


/--
[dickIntegrand_continuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickIntegrand_continuous
  {f : ℝ → ℝ}
-- given
  (h : Continuous f) :
-- imply
  Continuous (fun t : ℝ => f (t - 1) / max t 1) := by
-- proof
  apply Continuous.div
  · exact h.comp (continuous_id.sub continuous_const)
  · exact continuous_id.max continuous_const
  ·
    intro t
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))

/--
[dickApprox_continuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickApprox_continuous
-- given
  (n : ℕ) :
-- imply
  Continuous (dickApprox n) := by
-- proof
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (dickStep _)
    unfold dickStep
    apply Continuous.sub continuous_const
    have hcont : Continuous (fun t : ℝ => dickApprox n (t - 1) / max t 1) :=
      dickIntegrand_continuous ih
    have hprim : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, dickApprox n (t - 1) / max t 1) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hderiv : HasDerivAt
        (fun u => ∫ t in (1 : ℝ)..u, dickApprox n (t - 1) / max t 1)
        (dickApprox n (u - 1) / max u 1) u := by
        apply intervalIntegral.integral_hasDerivAt_right
        · exact hcont.continuousOn.intervalIntegrable
        · exact hcont.stronglyMeasurableAtFilter _ _
        · exact hcont.continuousAt
      exact hderiv.continuousAt
    exact hprim.comp (continuous_id.max continuous_const)

/--
[dickApprox_agree_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickApprox_agree_succ :
-- imply
  ∀ (n : ℕ) (x : ℝ), x ≤ (n : ℝ) + 1 →
    dickApprox (n + 1) x = dickApprox n x := by
-- proof
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx1 : x ≤ 1 := by simpa using hx
    have h1 : dickApprox 1 x = 1 := by
      change dickStep (dickApprox 0) x = 1
      unfold dickStep
      have hmax : max x 1 = 1 := max_eq_right hx1
      rw [hmax]
      simp
    rw [h1]
    rfl
  | succ n ih =>
    intro x hx
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    have hx2 : x ≤ (n : ℝ) + 2 := by
      have : x ≤ ((n + 1 : ℕ) : ℝ) + 1 := hx
      rwa [hcast] at this
    change dickStep (dickApprox (n + 1)) x = dickStep (dickApprox n) x
    unfold dickStep
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have h1le : (1 : ℝ) ≤ max x 1 := le_max_right _ _
    have htmem : t ∈ Set.Icc (1 : ℝ) (max x 1) := by
      have : Set.uIcc (1 : ℝ) (max x 1) = Set.Icc 1 (max x 1) := Set.uIcc_of_le h1le
      rwa [this] at ht
    have ht_le : t ≤ max x 1 := htmem.2
    have hmax_le : max x 1 ≤ (n : ℝ) + 2 := by
      apply max_le hx2
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    have hsub : t - 1 ≤ (n : ℝ) + 1 := by linarith [le_trans ht_le hmax_le]
    have heq := ih (t - 1) hsub
    change dickApprox (n + 1) (t - 1) / max t 1 = dickApprox n (t - 1) / max t 1
    rw [heq]

/--
[dickApprox_agree_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickApprox_agree_le
  {n m : ℕ}
  {x : ℝ}
-- given
  (h : n ≤ m)
  (h' : x ≤ (n : ℝ) + 1) :
-- imply
  dickApprox m x = dickApprox n x := by
-- proof
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ k hkn ih =>
    have hx' : x ≤ (k : ℝ) + 1 := by
      have hnk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkn
      linarith [h']
    rwa [dickApprox_agree_succ k x hx']

/--
[dickApprox_hasDerivAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickApprox_hasDerivAt
  {N : ℕ}
  {u : ℝ}
-- given
  (h : u > 1) :
-- imply
  HasDerivAt (dickApprox (N + 1)) (-(dickApprox N (u - 1) / u)) u := by
-- proof
  have hcont : Continuous (fun t : ℝ => dickApprox N (t - 1) / max t 1) :=
    dickIntegrand_continuous (dickApprox_continuous N)
  have hprim : HasDerivAt
    (fun x => ∫ t in (1 : ℝ)..x, dickApprox N (t - 1) / max t 1)
    (dickApprox N (u - 1) / max u 1) u := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hcont.continuousOn.intervalIntegrable
    · exact hcont.stronglyMeasurableAtFilter _ _
    · exact hcont.continuousAt
  have hmax_eq : max u 1 = u := max_eq_left (le_of_lt h)
  have hev :
    (fun x => ∫ t in (1 : ℝ)..(max x 1), dickApprox N (t - 1) / max t 1) =ᶠ[nhds u]
      (fun x => ∫ t in (1 : ℝ)..x, dickApprox N (t - 1) / max t 1) := by
    have hmem : Set.Ioi (1 : ℝ) ∈ nhds u := Ioi_mem_nhds h
    filter_upwards [hmem] with y hy
    simp only [Set.mem_Ioi] at hy
    rw [max_eq_left (le_of_lt hy)]
  have hcomp : HasDerivAt
    (fun x => ∫ t in (1 : ℝ)..(max x 1), dickApprox N (t - 1) / max t 1)
    (dickApprox N (u - 1) / max u 1) u :=
    hprim.congr_of_eventuallyEq hev
  rw [hmax_eq] at hcomp
  have hsub : HasDerivAt
    (fun x => 1 - ∫ t in (1 : ℝ)..(max x 1), dickApprox N (t - 1) / max t 1)
    (0 - dickApprox N (u - 1) / u) u :=
    (hasDerivAt_const u (1 : ℝ)).sub hcomp
  have hzero : (0 : ℝ) - dickApprox N (u - 1) / u = -(dickApprox N (u - 1) / u) := by ring
  rw [hzero] at hsub
  have hstep : dickApprox (N + 1) =
    (fun x => 1 - ∫ t in (1 : ℝ)..(max x 1), dickApprox N (t - 1) / max t 1) := by
    funext x
    simp [dickApprox, dickStep]
  rwa [hstep]

/--
[dickRho_of_neg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_of_neg
  {x : ℝ}
-- given
  (h : x < 0) :
-- imply
  dickRho x = 0 := by
-- proof
  unfold dickRho
  simp [h]

/--
[dickRho_of_nonneg_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_of_nonneg_le
  {x : ℝ}
  {n : ℕ}
-- given
  (h₀ : x ≥ 0)
  (h₁ : x ≤ (n : ℝ)) :
-- imply
  dickRho x = dickApprox n x := by
-- proof
  have hneg : ¬ x < 0 := by linarith [h₀]
  have hceil : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr h₁
  have hnn : (0 : ℝ) ≤ (⌈x⌉₊ : ℝ) := Nat.cast_nonneg _
  have hx1 : x ≤ (⌈x⌉₊ : ℝ) + 1 := le_trans (Nat.le_ceil x) (by linarith)
  have hagree := dickApprox_agree_le hceil hx1
  unfold dickRho
  simp only [hneg, ite_false]
  exact hagree.symm

/--
[dickRho_eq_one_of_mem_Icc](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_eq_one_of_mem_Icc
  {x : ℝ}
-- given
  (h : x ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  dickRho x = 1 := by
-- proof
  obtain ⟨h0, h1⟩ := h
  exact (dickRho_of_nonneg_le h0 (by simpa using h1)).trans
    (dickApprox_eq_one_of_le_one 1 x h1)

/--
[dickRho_continuousOn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_continuousOn :
-- imply
  ContinuousOn dickRho (Set.Ici (0 : ℝ)) := by
-- proof
  intro x hx
  simp only [Set.mem_Ici] at hx
  obtain ⟨N, hN⟩ := exists_nat_ge x
  have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hNle : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hxN1 : x < ((N + 1 : ℕ) : ℝ) := lt_of_le_of_lt hN hNle
  have hN' : x ≤ ((N + 1 : ℕ) : ℝ) := le_of_lt hxN1
  have hcont : ContinuousWithinAt (dickApprox (N + 1)) (Set.Ici 0) x :=
    (dickApprox_continuous _).continuousWithinAt
  have heq_at : dickRho x = dickApprox (N + 1) x := dickRho_of_nonneg_le hx hN'
  apply hcont.congr_of_eventuallyEq
  ·
    have hmem : Set.Iio ((N + 1 : ℕ) : ℝ) ∈ nhds x := Iio_mem_nhds hxN1
    have hmemW : Set.Iio ((N + 1 : ℕ) : ℝ) ∈ nhdsWithin x (Set.Ici 0) :=
      mem_nhdsWithin_of_mem_nhds hmem
    filter_upwards [hmemW, self_mem_nhdsWithin] with y hy1 hy2
    simp only [Set.mem_Iio] at hy1
    simp only [Set.mem_Ici] at hy2
    have hyle : y ≤ ((N + 1 : ℕ) : ℝ) := le_of_lt hy1
    have : dickRho y = dickApprox (N + 1) y := dickRho_of_nonneg_le hy2 hyle
    rw [this]
  · exact heq_at

/--
[dickRho_hasDerivAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_hasDerivAt
  {u : ℝ}
-- given
  (h : u > 1) :
-- imply
  HasDerivAt dickRho (-(dickRho (u - 1) / u)) u := by
-- proof
  obtain ⟨N, hN⟩ := exists_nat_ge u
  have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hsub0 : (0 : ℝ) ≤ u - 1 := by linarith
  have hsubN : u - 1 ≤ (N : ℝ) := by linarith
  have hRho_sub : dickRho (u - 1) = dickApprox N (u - 1) :=
    dickRho_of_nonneg_le hsub0 hsubN
  have hNM : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have huM : u < ((N + 1 : ℕ) : ℝ) := lt_of_le_of_lt hN hNM
  have happrox : HasDerivAt (dickApprox (N + 1)) (-(dickApprox N (u - 1) / u)) u :=
    dickApprox_hasDerivAt h
  have hev : dickRho =ᶠ[nhds u] dickApprox (N + 1) := by
    have h1 : Set.Iio ((N + 1 : ℕ) : ℝ) ∈ nhds u := Iio_mem_nhds huM
    have h2 : Set.Ioi (0 : ℝ) ∈ nhds u := Ioi_mem_nhds (by linarith)
    filter_upwards [h1, h2] with y hy1 hy2
    simp only [Set.mem_Iio] at hy1
    simp only [Set.mem_Ioi] at hy2
    have hyle : y ≤ ((N + 1 : ℕ) : ℝ) := le_of_lt hy1
    have hy0 : (0 : ℝ) ≤ y := le_of_lt hy2
    have : dickRho y = dickApprox (N + 1) y := dickRho_of_nonneg_le hy0 hyle
    rw [this]
  have htrans := happrox.congr_of_eventuallyEq hev
  rwa [← hRho_sub] at htrans

/--
[hasDerivAt_of_one_lt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma isDickmanDeBruijn_hasDerivAt_of_one_lt
  {σ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : IsDickmanDeBruijn σ)
  (h' : u > 1) :
-- imply
  HasDerivAt σ (-(σ (u - 1) / u)) u := by
-- proof
  obtain ⟨hdiff, heq⟩ := h.2.2.2.2 u h'
  apply (show deriv σ u = -(σ (u - 1) / u) from ?_).symm ▸ hdiff.hasDerivAt
  have : u * deriv σ u = -σ (u - 1) := by linarith [heq]
  field_simp at this ⊢
  linarith [this]

/--
[dick_unique_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dick_unique_aux
  {σ ρ : ℝ → ℝ}
-- given
  (h₀ : IsDickmanDeBruijn σ)
  (h₁ : IsDickmanDeBruijn ρ) :
-- imply
  ∀ n : ℕ, ∀ x : ℝ, x ≥ 0 → x ≤ (n : ℝ) + 1 → σ x = ρ x := by
-- proof
  intro n
  induction n with
  | zero =>
    intro x h0 hx
    have hx1 : x ≤ 1 := by simpa using hx
    have hσ1 := h₀.2.2.2.1 x ⟨h0, hx1⟩
    have hρ1 := h₁.2.2.2.1 x ⟨h0, hx1⟩
    rw [hσ1, hρ1]
  | succ n ih =>
    intro x h0 hx
    if hxle : x ≤ (n : ℝ) + 1 then
      exact ih x h0 hxle
    else
      have hab : (n : ℝ) + 1 < x := lt_of_not_ge hxle
      have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
      have hx2 : x ≤ (n : ℝ) + 2 := by
        have : x ≤ ((n + 1 : ℕ) : ℝ) + 1 := hx
        rwa [hcast] at this
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith
      have hsub_set : Set.Icc ((n : ℝ) + 1) x ⊆ Set.Ici (0 : ℝ) := by
        intro y hy
        simp only [Set.mem_Icc] at hy
        simp only [Set.mem_Ici]
        linarith [hy.1, hn1]
      have hcont : ContinuousOn (fun y => σ y - ρ y) (Set.Icc ((n : ℝ) + 1) x) := by
        apply ContinuousOn.sub
        · exact h₀.2.2.1.mono hsub_set
        · exact h₁.2.2.1.mono hsub_set
      have hdiff : DifferentiableOn ℝ (fun y => σ y - ρ y) (Set.Ioo ((n : ℝ) + 1) x) := by
        intro y hy
        simp only [Set.mem_Ioo] at hy
        have hy1 : (1 : ℝ) < y := by
          have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
          linarith [hy.1]
        exact ((h₀.2.2.2.2 y hy1).1.sub (h₁.2.2.2.2 y hy1).1).differentiableWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope _ hab hcont hdiff
      simp only [Set.mem_Ioo] at hc_mem
      have hc1 : (1 : ℝ) < c := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith [hc_mem.1]
      have hc_sub_mem : c - 1 ≤ (n : ℝ) + 1 := by linarith [hc_mem.2, hx2]
      have hc_sub_nonneg : (0 : ℝ) ≤ c - 1 := by
        have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        linarith [hc_mem.1]
      have heq_sub : σ (c - 1) = ρ (c - 1) := ih (c - 1) hc_sub_nonneg hc_sub_mem
      have hσh := isDickmanDeBruijn_hasDerivAt_of_one_lt h₀ hc1
      have hρh := isDickmanDeBruijn_hasDerivAt_of_one_lt h₁ hc1
      have hsub : HasDerivAt (fun y => σ y - ρ y) 0 c := by
        have h := hσh.sub hρh
        have hval : -(σ (c - 1) / c) - -(ρ (c - 1) / c) = 0 := by rw [heq_sub]; ring
        rwa [hval] at h
      have hderiv_eq : deriv (fun y => σ y - ρ y) c = 0 := hsub.deriv
      have hbase : σ ((n : ℝ) + 1) = ρ ((n : ℝ) + 1) := ih _ hn1 (by linarith)
      have hslope : (σ x - ρ x - (σ ((n : ℝ) + 1) - ρ ((n : ℝ) + 1))) / (x - ((n : ℝ) + 1)) =
        0 := by
        rw [← hc_eq, hderiv_eq]
      have hne : x - ((n : ℝ) + 1) ≠ 0 := by linarith [hab]
      have hnum : σ x - ρ x - (σ ((n : ℝ) + 1) - ρ ((n : ℝ) + 1)) = 0 := by
        have := (div_eq_zero_iff).mp hslope
        obtain h | h := this
        · exact h
        · exact absurd h hne
      rw [hbase] at hnum
      linarith [hnum]

/--
[dick_unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dick_unique
  {σ ρ : ℝ → ℝ}
-- given
  (h₀ : IsDickmanDeBruijn σ)
  (h₁ : IsDickmanDeBruijn ρ) :
-- imply
  σ = ρ := by
-- proof
  funext x
  if hxneg : x < 0 then
    rw [h₀.1 x hxneg, h₁.1 x hxneg]
  else
    have hx0 : (0 : ℝ) ≤ x := le_of_not_gt hxneg
    obtain ⟨n, hn⟩ := exists_nat_ge x
    apply dick_unique_aux h₀ h₁ n x hx0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith [hn]

/--
[dickRho_contAt_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_contAt_of_pos
  {w : ℝ}
-- given
  (h : w > 0) :
-- imply
  ContinuousAt dickRho w := by
-- proof
  apply dickRho_continuousOn.continuousAt
  apply Filter.mem_of_superset (Ioi_mem_nhds h)
  intro y hy
  simp only [Set.mem_Ioi] at hy
  simp only [Set.mem_Ici]
  linarith

/--
[dickRho_contOn_Ioi](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_contOn_Ioi :
-- imply
  ContinuousOn dickRho (Set.Ioi 0) := by
-- proof
  apply dickRho_continuousOn.mono
  intro y hy
  simp only [Set.mem_Ioi] at hy
  simp only [Set.mem_Ici]
  linarith

/--
[dickRho_meas_at_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_meas_at_pos
  {w : ℝ}
-- given
  (h : w > 0) :
-- imply
  StronglyMeasurableAtFilter dickRho (nhds w) MeasureTheory.volume :=
-- proof
  ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi dickRho_contOn_Ioi w
    (Set.mem_Ioi.mpr h)

/--
[dickRho_intble](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_intble
  {a b : ℝ}
-- given
  (h₀ : a ≥ 0)
  (h₁ : b ≥ 0) :
-- imply
  IntervalIntegrable dickRho MeasureTheory.volume a b := by
-- proof
  apply ContinuousOn.intervalIntegrable
  apply dickRho_continuousOn.mono
  intro y hy
  simp only [Set.mem_Ici]
  rw [Set.mem_uIcc] at hy
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hy <;> linarith [h₀, h₁]

/--
[dickPrim_hasDerivAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickPrim_hasDerivAt
  {w : ℝ}
-- given
  (h : w > 0) :
-- imply
  HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, dickRho t) (dickRho w) w := by
-- proof
  apply intervalIntegral.integral_hasDerivAt_right
  · exact dickRho_intble le_rfl (le_of_lt h)
  · exact dickRho_meas_at_pos h
  · exact dickRho_contAt_of_pos h

/--
[dickPrim_eq_id](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickPrim_eq_id
  {w : ℝ}
-- given
  (h : w ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  (∫ t in (0 : ℝ)..w, dickRho t) = w := by
-- proof
  obtain ⟨hw0, hw1⟩ := h
  have hcongr : (∫ t in (0 : ℝ)..w, dickRho t) = ∫ _ in (0 : ℝ)..w, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.mem_uIcc] at ht
    apply dickRho_eq_one_of_mem_Icc
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ht <;> constructor <;> linarith
  rw [hcongr, intervalIntegral.integral_const]
  simp

/--
[dickPrim_hasDerivWithinAt_right_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickPrim_hasDerivWithinAt_right_zero :
-- imply
  HasDerivWithinAt (fun u => ∫ t in (0 : ℝ)..u, dickRho t) (dickRho 0)
    (Set.Ici 0) 0 := by
-- proof
  have heq :
    (fun u => ∫ t in (0 : ℝ)..u, dickRho t) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ici 0)] id := by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) := by
      have h1 : Set.Iic (1 : ℝ) ∈ nhds (0 : ℝ) := by
        apply Filter.mem_of_superset (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        intro y hy
        simp only [Set.mem_Iio] at hy
        simp only [Set.mem_Iic]
        linarith
      have h2 := mem_nhdsWithin_of_mem_nhds h1 (t := Set.Ici (0 : ℝ))
      have h3 := Filter.inter_mem self_mem_nhdsWithin h2
      rwa [Set.Ici_inter_Iic] at h3
    filter_upwards [hmem] with y hy
    simp only [id_eq]
    exact dickPrim_eq_id hy
  have hval : (∫ t in (0 : ℝ)..(0 : ℝ), dickRho t) = id (0 : ℝ) := by
    simp [intervalIntegral.integral_same]
  have h := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq heq hval
  have hρ0 : dickRho 0 = 1 := dickRho_eq_one_of_mem_Icc ⟨le_rfl, zero_le_one⟩
  rwa [hρ0]

/--
[dickPrim_contWithin_at_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickPrim_contWithin_at_zero :
-- imply
  ContinuousWithinAt (fun u => ∫ t in (0 : ℝ)..u, dickRho t) (Set.Ici 0) 0 :=
-- proof
  dickPrim_hasDerivWithinAt_right_zero.continuousWithinAt

/--
[dickPrim_contOn_Ici](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickPrim_contOn_Ici :
-- imply
  ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, dickRho t) (Set.Ici 0) := by
-- proof
  intro w hw
  simp only [Set.mem_Ici] at hw
  obtain rfl | hpos := eq_or_lt_of_le hw
  · exact dickPrim_contWithin_at_zero
  · exact (dickPrim_hasDerivAt hpos).continuousAt.continuousWithinAt

/--
[dickApprox1_hasDerivWithinAt_right](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickApprox1_hasDerivWithinAt_right :
-- imply
  HasDerivWithinAt (dickApprox 1) (-(dickApprox 0 ((1 : ℝ) - 1) / max (1 : ℝ) 1))
    (Set.Ici 1) 1 := by
-- proof
  have hcont : Continuous (fun t : ℝ => dickApprox 0 (t - 1) / max t 1) :=
    dickIntegrand_continuous (dickApprox_continuous 0)
  have hprim : HasDerivAt
    (fun y => ∫ t in (1 : ℝ)..y, dickApprox 0 (t - 1) / max t 1)
    (dickApprox 0 ((1 : ℝ) - 1) / max (1 : ℝ) 1) 1 := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hcont.continuousOn.intervalIntegrable
    · exact hcont.stronglyMeasurableAtFilter _ _
    · exact hcont.continuousAt
  have hev :
    (fun y => ∫ t in (1 : ℝ)..(max y 1), dickApprox 0 (t - 1) / max t 1) =ᶠ[nhdsWithin (1 : ℝ) (Set.Ici 1)]
      (fun y => ∫ t in (1 : ℝ)..y, dickApprox 0 (t - 1) / max t 1) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Set.mem_Ici] at hy
    rw [max_eq_left hy]
  have hval_at :
    (fun y => ∫ t in (1 : ℝ)..(max y 1), dickApprox 0 (t - 1) / max t 1) 1 =
      (fun y => ∫ t in (1 : ℝ)..y, dickApprox 0 (t - 1) / max t 1) 1 := by simp
  have hcomp : HasDerivWithinAt
    (fun y => ∫ t in (1 : ℝ)..(max y 1), dickApprox 0 (t - 1) / max t 1)
    (dickApprox 0 ((1 : ℝ) - 1) / max (1 : ℝ) 1) (Set.Ici 1) 1 :=
    hprim.hasDerivWithinAt.congr_of_eventuallyEq hev hval_at
  have hc : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Ici (1 : ℝ)) 1 :=
    (hasDerivAt_const 1 (1 : ℝ)).hasDerivWithinAt
  have h := hc.sub hcomp
  have hstep : dickApprox 1 =
    fun y => 1 - ∫ t in (1 : ℝ)..(max y 1), dickApprox 0 (t - 1) / max t 1 := by
    funext y
    simp [dickApprox, dickStep]
  rw [hstep]
  simpa [Pi.sub_def] using h

/--
[dickRho_approx1_on_Icc12](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_approx1_on_Icc12
  {y : ℝ}
-- given
  (h : y ∈ Set.Icc (1 : ℝ) 2) :
-- imply
  dickRho y = dickApprox 1 y := by
-- proof
  obtain ⟨hy1, hy2⟩ := h
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have h2 : y ≤ ((2 : ℕ) : ℝ) := by exact_mod_cast hy2
  have e1 : dickRho y = dickApprox 2 y := dickRho_of_nonneg_le hy0 h2
  have e2 : dickApprox 2 y = dickApprox 1 y := by
    apply dickApprox_agree_succ 1 y
    have h1c : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [h1c]
    linarith
  rwa [e1]

/--
[dickRho_hasDerivWithinAt_right_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_hasDerivWithinAt_right_one :
-- imply
  HasDerivWithinAt dickRho (-(dickRho ((1 : ℝ) - 1) / 1)) (Set.Ici 1) 1 := by
-- proof
  have hmem : Set.Icc (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ici 1) := by
    have h1 : Set.Iic (2 : ℝ) ∈ nhds (1 : ℝ) := by
      apply Filter.mem_of_superset (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
      intro y hy
      simp only [Set.mem_Iio] at hy
      simp only [Set.mem_Iic]
      linarith
    have h2 := mem_nhdsWithin_of_mem_nhds h1 (t := Set.Ici (1 : ℝ))
    have h3 := Filter.inter_mem self_mem_nhdsWithin h2
    rwa [Set.Ici_inter_Iic] at h3
  have hev : dickRho =ᶠ[nhdsWithin (1 : ℝ) (Set.Ici 1)] dickApprox 1 := by
    filter_upwards [hmem] with y hy
    exact dickRho_approx1_on_Icc12 hy
  have hval_at : dickRho 1 = dickApprox 1 1 :=
    dickRho_approx1_on_Icc12 ⟨le_rfl, by norm_num⟩
  have hval : (-(dickApprox 0 ((1 : ℝ) - 1) / max (1 : ℝ) 1)) =
      (-(dickRho ((1 : ℝ) - 1) / 1)) := by
    have h1 : dickApprox 0 ((1 : ℝ) - 1) = 1 := rfl
    have h2 : dickRho ((1 : ℝ) - 1) = 1 := by
      have h10 : ((1 : ℝ) - 1) = 0 := sub_self 1
      rw [h10, dickRho_eq_one_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
    rw [h1, h2, max_self]
  have h := dickApprox1_hasDerivWithinAt_right.congr_of_eventuallyEq hev hval_at
  rwa [hval] at h

/--
[dickRho_avg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_avg
  {x : ℝ}
-- given
  (h : x ≥ 1) :
-- imply
  x * dickRho x = ∫ t in (x - 1)..x, dickRho t := by
-- proof
  have hJ1maps : Set.Icc 1 x ⊆ Set.Ici 0 := by
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_Ici]
    linarith [hy.1]
  have hJ1 : ContinuousOn (fun u => ∫ t in (0 : ℝ)..u, dickRho t) (Set.Icc 1 x) :=
    dickPrim_contOn_Ici.mono hJ1maps
  have hJ0maps : Set.Icc 0 x ⊆ Set.Ici 0 := by
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_Ici]
    linarith [hy.1]
  have hJ0 : ContinuousOn (fun w => ∫ t in (0 : ℝ)..w, dickRho t) (Set.Icc 0 x) :=
    dickPrim_contOn_Ici.mono hJ0maps
  have hsubC : ContinuousOn (fun u : ℝ => u - 1) (Set.Icc 1 x) :=
    (continuous_id.sub continuous_const).continuousOn
  have hmapsC : Set.MapsTo (fun u : ℝ => u - 1) (Set.Icc 1 x) (Set.Icc 0 x) := by
    intro u hu
    simp only [Set.mem_Icc] at hu ⊢
    constructor <;> linarith [h, hu.1, hu.2]
  have hH : ContinuousOn ((fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun u => u - 1))
    (Set.Icc 1 x) :=
    hJ0.comp hsubC hmapsC
  have hGcont : ContinuousOn ((fun u => ∫ t in (0 : ℝ)..u, dickRho t) - (fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun u => u - 1)) (Set.Icc 1 x) :=
    hJ1.sub hH
  have hFcont : ContinuousOn ((id : ℝ → ℝ) * dickRho) (Set.Icc 1 x) := by
    apply ContinuousOn.mul continuous_id.continuousOn
    apply dickRho_continuousOn.mono
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_Ici]
    linarith [hy.1]
  have hρ1 : dickRho 1 = 1 := dickRho_eq_one_of_mem_Icc ⟨zero_le_one, le_rfl⟩
  have hJJ1 : (∫ t in (0 : ℝ)..(1 : ℝ), dickRho t) = 1 :=
    dickPrim_eq_id ⟨zero_le_one, le_rfl⟩
  have hJJ0' : (∫ t in (0 : ℝ)..((1 : ℝ) - 1), dickRho t) = 0 := by
    rw [sub_self, intervalIntegral.integral_same]
  have hbase : ((id : ℝ → ℝ) * dickRho) 1 = ((fun u => ∫ t in (0 : ℝ)..u, dickRho t) - (fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun u => u - 1)) 1 := by
    change id 1 * dickRho 1 = (∫ t in (0 : ℝ)..(1 : ℝ), dickRho t) - ∫ t in (0 : ℝ)..((1 : ℝ) - 1), dickRho t
    rw [id_eq, hρ1, hJJ1, hJJ0']
    ring
  have hFderiv : ∀ u ∈ Set.Ico (1 : ℝ) x,
    HasDerivWithinAt ((id : ℝ → ℝ) * dickRho) (dickRho u - dickRho (u - 1))
      (Set.Ici u) u := by
    intro u hu
    rw [Set.mem_Ico] at hu
    obtain rfl | hu1 := eq_or_lt_of_le hu.1
    ·
      have hid : HasDerivWithinAt id (1 : ℝ) (Set.Ici (1 : ℝ)) 1 :=
        (hasDerivAt_id 1).hasDerivWithinAt
      have hmul := hid.mul dickRho_hasDerivWithinAt_right_one
      have hval : (1 : ℝ) * dickRho 1 + id 1 * -(dickRho ((1 : ℝ) - 1) / 1) =
          dickRho 1 - dickRho ((1 : ℝ) - 1) := by
        rw [id_eq]
        ring
      rwa [hval] at hmul
    ·
      have hρ := dickRho_hasDerivAt hu1
      have hmul := (hasDerivAt_id u).mul hρ
      have hu0 : u ≠ 0 := by linarith
      apply HasDerivAt.hasDerivWithinAt
      convert hmul
      rw [id_eq]
      field_simp
      ring
  have hGderiv : ∀ u ∈ Set.Ico (1 : ℝ) x,
    HasDerivWithinAt ((fun u => ∫ t in (0 : ℝ)..u, dickRho t) - (fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun u => u - 1))
      (dickRho u - dickRho (u - 1)) (Set.Ici u) u := by
    intro u hu
    rw [Set.mem_Ico] at hu
    have hu0' : (0 : ℝ) < u := by linarith [hu.1]
    have hJ1u : HasDerivWithinAt (fun w => ∫ t in (0 : ℝ)..w, dickRho t)
      (dickRho u) (Set.Ici u) u :=
      (dickPrim_hasDerivAt hu0').hasDerivWithinAt
    obtain rfl | hu1 := eq_or_lt_of_le hu.1
    ·
      have h10 : ((1 : ℝ) - 1) = (0 : ℝ) := sub_self 1
      rw [h10]
      have hsubw : HasDerivWithinAt (fun v : ℝ => v - 1) 1 (Set.Ici (1 : ℝ)) 1 :=
        (HasDerivAt.sub_const (1 : ℝ) (hasDerivAt_id 1)).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun v : ℝ => v - 1) (Set.Ici (1 : ℝ)) (Set.Ici (0 : ℝ)) := by
        intro v hv
        simp only [Set.mem_Ici] at hv ⊢
        linarith
      have hJ0 : HasDerivWithinAt (fun w => ∫ t in (0 : ℝ)..w, dickRho t) (dickRho 0)
        (Set.Ici 0) ((fun v : ℝ => v - 1) 1) := by
        have e : ((fun v : ℝ => v - 1) 1) = (0 : ℝ) := by simp
        exact e ▸ dickPrim_hasDerivWithinAt_right_zero
      have hcomp : HasDerivWithinAt
        ((fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun v => v - 1))
        (dickRho 0 * 1) (Set.Ici 1) 1 :=
        HasDerivWithinAt.comp 1 hJ0 hsubw hmaps
      have h := hJ1u.sub hcomp
      rwa [mul_one] at h
    ·
      have hsubpos : (0 : ℝ) < u - 1 := by linarith
      have hJ2 := dickPrim_hasDerivAt hsubpos
      have hg : HasDerivAt (fun v : ℝ => v - 1) 1 u :=
        HasDerivAt.sub_const (1 : ℝ) (hasDerivAt_id u)
      have hcomp : HasDerivWithinAt
        ((fun w => ∫ t in (0 : ℝ)..w, dickRho t) ∘ (fun v => v - 1))
        (dickRho (u - 1) * 1) (Set.Ici u) u :=
        (HasDerivAt.comp u hJ2 hg).hasDerivWithinAt
      have h := hJ1u.sub hcomp
      rwa [mul_one] at h
  have heq := eq_of_has_deriv_right_eq hFderiv hGderiv hFcont hGcont hbase
  have hxmem : x ∈ Set.Icc (1 : ℝ) x := ⟨h, le_rfl⟩
  have hxx := heq x hxmem
  have hxx' : x * dickRho x =
      (∫ t in (0 : ℝ)..x, dickRho t) - (∫ t in (0 : ℝ)..(x - 1), dickRho t) := hxx
  have hx10 : (0 : ℝ) ≤ x - 1 := by linarith
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hint01 := dickRho_intble le_rfl hx10
  have hint1x := dickRho_intble hx10 hx0
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint01 hint1x
  have hfin : (∫ t in (0 : ℝ)..x, dickRho t) - (∫ t in (0 : ℝ)..(x - 1), dickRho t) =
      ∫ t in (x - 1)..x, dickRho t := by linarith [hadd]
  rwa [hfin] at hxx'

/--
[dickRho_antitoneOn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_antitoneOn
  {n : ℕ}
-- given
  (h : ∀ x : ℝ, x ≥ 0 → x ≤ (n : ℝ) + 1 → dickRho x ≥ 0) :
-- imply
  AntitoneOn dickRho (Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2)) := by
-- proof
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  ·
    apply dickRho_continuousOn.mono
    intro y hy
    simp only [Set.mem_Icc] at hy
    simp only [Set.mem_Ici]
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith [hy.1]
  ·
    intro y hy
    rw [interior_Icc] at hy
    simp only [Set.mem_Ioo] at hy
    apply (dickRho_hasDerivAt _).differentiableAt.differentiableWithinAt
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith [hy.1]
  ·
    intro y hy
    rw [interior_Icc] at hy
    simp only [Set.mem_Ioo] at hy
    have hy1 : (1 : ℝ) < y := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith [hy.1]
    have hderiv : deriv dickRho y = -(dickRho (y - 1) / y) :=
      (dickRho_hasDerivAt hy1).deriv
    rw [hderiv]
    have hsub0 : (0 : ℝ) ≤ y - 1 := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith [hy.1]
    have hsub1 : y - 1 ≤ (n : ℝ) + 1 := by linarith [hy.2]
    have hnn_val := h (y - 1) hsub0 hsub1
    have hypos : (0 : ℝ) < y := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith [hy.1]
    have hle : (0 : ℝ) ≤ dickRho (y - 1) / y := div_nonneg hnn_val (le_of_lt hypos)
    linarith

/--
[dickRho_range_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma dickRho_range_aux :
-- imply
  ∀ n : ℕ, ∀ x : ℝ, x ≥ 0 → x ≤ (n : ℝ) + 1 →
    dickRho x ≥ 0 ∧ dickRho x ≤ 1 := by
-- proof
  intro n
  induction n with
  | zero =>
    intro x h0 hx
    have hx1 : x ≤ 1 := by simpa using hx
    have heq := dickRho_eq_one_of_mem_Icc ⟨h0, hx1⟩
    rw [heq]
    exact ⟨zero_le_one, le_rfl⟩
  | succ n ih =>
    intro x h0 hx
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hx
    if hxle : x ≤ (n : ℝ) + 1 then
      exact ih x h0 hxle
    else
      have hlt : (n : ℝ) + 1 < x := lt_of_not_ge hxle
      have hanti := dickRho_antitoneOn (fun z hz0 hz1 => (ih z hz0 hz1).1)
      have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hmemL : ((n : ℝ) + 1) ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2) :=
        ⟨le_rfl, by linarith⟩
      have hmemX : x ∈ Set.Icc ((n : ℝ) + 1) ((n : ℝ) + 2) := ⟨le_of_lt hlt, hx⟩
      have hle_anti : dickRho x ≤ dickRho ((n : ℝ) + 1) := hanti hmemL hmemX hlt.le
      have hbase := ih ((n : ℝ) + 1) (by linarith) (by linarith)
      have hupper : dickRho x ≤ 1 := le_trans hle_anti hbase.2
      refine ⟨?_, hupper⟩
      by_contra hcon
      have hneg : dickRho x < 0 := lt_of_not_ge hcon
      have hx1 : (1 : ℝ) ≤ x := by linarith [hlt]
      have havg := dickRho_avg hx1
      have hxsub0 : (0 : ℝ) ≤ x - 1 := by linarith [hx1]
      have hx0' : (0 : ℝ) ≤ x := by linarith [hx1]
      have hpoint : ∀ t ∈ Set.Icc (x - 1) x, dickRho x ≤ dickRho t := by
        intro t ht
        simp only [Set.mem_Icc] at ht
        if ht1 : t ≤ (n : ℝ) + 1 then
          have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1, hxsub0]
          have hnn_t := (ih t ht0 ht1).1
          linarith [hneg]
        else
          have hgt : (n : ℝ) + 1 < t := lt_of_not_ge ht1
          apply hanti _ hmemX (by linarith [ht.2] : t ≤ x)
          constructor
          · exact hgt.le
          · linarith [ht.2, hx]
      have hint1 := dickRho_intble hxsub0 hx0'
      have hconst : IntervalIntegrable (fun _ => dickRho x) MeasureTheory.volume
        (x - 1) x :=
        continuous_const.continuousOn.intervalIntegrable
      have hmono := intervalIntegral.integral_mono_on (by linarith : x - 1 ≤ x)
        hconst hint1 (fun t ht => hpoint t ht)
      have hconstval : (∫ _ in (x - 1)..x, dickRho x) = dickRho x := by
        rw [intervalIntegral.integral_const]
        have hsimp : x - (x - 1) = (1 : ℝ) := by ring
        rw [hsimp, one_smul]
      rw [hconstval] at hmono
      rw [← havg] at hmono
      have hsubpos : (0 : ℝ) < x - 1 := by linarith [hlt]
      have hmul : (x - 1) * dickRho x < 0 := mul_neg_of_pos_of_neg hsubpos hneg
      have hlt2 : x * dickRho x < dickRho x := by linarith [hmul]
      linarith [hmono, hlt2]

/--
[existsUnique_isDickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijnExistsUnique.lean)
-/
@[path]
private lemma main :
-- imply
  ∃! ρ : ℝ → ℝ, IsDickmanDeBruijn ρ := by
-- proof
  have hRho_maps : Set.MapsTo dickRho (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    simp only [Set.mem_Ici] at hx
    simp only [Set.mem_Icc]
    obtain ⟨n, hn⟩ := exists_nat_ge x
    apply dickRho_range_aux n x hx
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith [hn]
  have hRho : IsDickmanDeBruijn dickRho := by
    refine ⟨?_, hRho_maps, dickRho_continuousOn, ?_, ?_⟩
    ·
      intro u hu
      exact dickRho_of_neg hu
    ·
      intro u hu
      exact dickRho_eq_one_of_mem_Icc hu
    ·
      intro u hu
      have hderiv := dickRho_hasDerivAt hu
      refine ⟨hderiv.differentiableAt, ?_⟩
      have hval : deriv dickRho u = -(dickRho (u - 1) / u) := hderiv.deriv
      have hu0 : u ≠ 0 := by linarith
      rw [hval]
      field_simp
      ring
  exact ⟨dickRho, hRho, fun σ hσ => dick_unique hσ hRho⟩


-- created on 2026-10-20
-- updated on 2026-12-28
