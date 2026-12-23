module
public import Syntax.Order.Sup
public import Structure.v1.Atlas.RealAnalysis.code.Integration.ModulusContinuity
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Set Filter Topology Finset Integration


/--
[modulusOfContinuity_tendsto_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℝ}
  {a b : ℝ}
-- given
  (h : a ≤ b)
  (p : ContinuousOn f (Icc a b)) :
-- imply
  Filter.Tendsto (modulusOfContinuity f a b) (𝓝[>] 0) (𝓝 0) := by
-- proof
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous p
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hfδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun η hη_mem hη_dist => ?_⟩
  simp only [Real.dist_eq, sub_zero] at hη_dist ⊢
  have hη_pos : (0 : ℝ) < η := hη_mem
  have hη_lt_δ : η < δ := by linarith [abs_of_pos hη_pos]
  have hle : ∀ d ∈ {abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)},
    d ≤ ε / 2 := by
    rintro d ⟨x, hx, y, hy, hxy, rfl⟩
    have hdist : dist x y < δ := by
      rw [Real.dist_eq]
      linarith
    have := hfδ x hx y hy hdist
    rw [Real.dist_eq] at this
    linarith
  have hne : ({abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)} : Set ℝ).Nonempty :=
    ⟨abs (f a - f a), a, ⟨le_refl a, h⟩, a, ⟨le_refl a, h⟩, by simp; linarith⟩
  have hsup_le : sSup {abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)} ≤ ε / 2 :=
    csSup_le hne hle
  have hbdd : (sup[z | z ∈ {abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)}] z < ∞) :=
    by
      simp only [Set.image_id']
      exact ⟨ε / 2, hle⟩
  simp only [Set.image_id'] at hbdd
  have hsup_nonneg : 0 ≤ sSup {abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)} :=
    le_csSup hbdd ⟨a, ⟨le_refl a, h⟩, a, ⟨le_refl a, h⟩, by simp; linarith, by simp⟩
  show abs (modulusOfContinuity f a b η) < ε
  unfold modulusOfContinuity
  rw [abs_of_nonneg hsup_nonneg]
  linarith

/--
[modulusOfContinuity_tendsto_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.modulusOfContinuity_tendsto_zero
  {f : ℝ → ℝ}
  {a b : ℝ}
-- given
  (hab : a ≤ b)
  (hf : ContinuousOn f (Icc a b)) :
-- imply
  Filter.Tendsto (modulusOfContinuity f a b) (𝓝[>] 0) (𝓝 0) :=
-- proof
  main hab hf

/--
[modulusOfContinuity_bddAbove](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.modulusOfContinuity_bddAbove
  {f : ℝ → ℝ}
  {a b η : ℝ}
-- given
  (hf : ContinuousOn f (Icc a b)) :
-- imply
  (sup[z | z ∈ {abs (f x - f y) | (x ∈ Icc a b) (y ∈ Icc a b) (_ : abs (x - y) ≤ η)}] z < ∞) := by
-- proof
  simp only [Set.image_id']
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨C + C, ?_⟩
  rintro d ⟨x, hx, y, hy, _, rfl⟩
  have h1 := hC x hx; have h2 := hC y hy
  rw [Real.norm_eq_abs] at h1 h2
  exact (abs_sub (f x) (f y)).trans (by linarith)



/--
[le_modulusOfContinuity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.le_modulusOfContinuity
  {f : ℝ → ℝ}
  {a b η : ℝ}
  {x : ℝ}
  {y : ℝ}
-- given
  (hf : ContinuousOn f (Icc a b))
  (hx : x ∈ Icc a b)
  (hy : y ∈ Icc a b)
  (hxy : abs (x - y) ≤ η) :
-- imply
  abs (f x - f y) ≤ modulusOfContinuity f a b η := by
-- proof
  have hbdd := modulusOfContinuity_bddAbove (f := f) (a := a) (b := b) (η := η) hf
  simp only [Set.image_id'] at hbdd
  exact le_csSup hbdd ⟨x, hx, y, hy, hxy, rfl⟩



/--
[Partition.succ_sub_castSucc_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.Partition.succ_sub_castSucc_nonneg
  {a b : ℝ}
  {P : Partition a b}
  {i : Fin P.n} :
-- imply
  0 ≤ P.points i.succ - P.points i.castSucc :=
-- proof
  sub_nonneg.mpr (P.ordered.monotone Fin.castSucc_lt_succ.le)



/--
[Partition.le_mesh](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.Partition.le_mesh
  {a b : ℝ}
  {P : Partition a b}
  {i : Fin P.n} :
-- imply
  P.points i.succ - P.points i.castSucc ≤ P.mesh := by
-- proof
  have hne : P.n ≠ 0 := i.pos.ne'
  show P.points i.succ - P.points i.castSucc ≤
    (if h : P.n = 0 then (0 : ℝ) else Finset.sup' (Finset.univ (α := Fin P.n))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩)
      (fun i : Fin P.n => P.points i.succ - P.points i.castSucc))
  rw [dite_eq_right hne]
  exact Finset.le_sup' (fun i : Fin P.n => P.points i.succ - P.points i.castSucc)
    (Finset.mem_univ i)



/--
[Partition.sum_sub_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.Partition.sum_sub_eq
  {a b : ℝ}
  {P : Partition a b} :
-- imply
  ∑ i : Fin P.n, (P.points i.succ - P.points i.castSucc) = b - a := by
-- proof
  set g : ℕ → ℝ := fun j => if h : j < P.n + 1 then P.points ⟨j, h⟩ else 0
  suffices h : (Finset.range P.n).sum (fun i => g (i + 1) - g i) = b - a by
    rw [← h, ← Fin.sum_univ_eq_sum_range (fun i => g (i + 1) - g i)]
    congr 1; ext i
    simp only [g, show (↑i : ℕ) + 1 < P.n + 1 by omega,
      show (↑i : ℕ) < P.n + 1 by omega, dite_eq_left]
    congr 1
  rw [Finset.sum_range_sub]
  simp only [g, show P.n < P.n + 1 by omega, show (0 : ℕ) < P.n + 1 by omega, dite_eq_left]
  rw [show (⟨P.n, by omega⟩ : Fin (P.n + 1)) = Fin.last P.n from Fin.ext rfl,
    show (⟨0, by omega⟩ : Fin (P.n + 1)) = (0 : Fin (P.n + 1)) from Fin.ext rfl,
    P.last, P.first]



/--
[TaggedPartition.tag_mem_Icc](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.TaggedPartition.tag_mem_Icc
  {a b : ℝ}
  {T : TaggedPartition a b}
  {i : Fin T.n}
-- given
  (_ : a ≤ b) :
-- imply
  T.tags i ∈ Icc a b := by
-- proof
  refine ⟨?_, ?_⟩
  ·
    calc
      _ = T.points 0 := T.first.symm
      _ ≤ T.points i.castSucc := T.ordered.monotone (Fin.zero_le _)
      _ ≤ T.tags i := (T.tag_mem i).1
  ·
    calc
      _ ≤ T.points i.succ := (T.tag_mem i).2
      _ ≤ T.points (Fin.last T.n) := T.ordered.monotone (Fin.le_last _)
      _ = b := T.last



/--
[riemannSum_eq_fiber](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_eq_fiber
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T T' : TaggedPartition a b}
-- given
  (href : T.IsTaggedRefinement T') :
-- imply
  riemannSum f T = ∑ j : Fin T'.n, f (T.tags (href.assign j)) * (T'.points j.succ - T'.points j.castSucc) := by
-- proof
  unfold riemannSum
  conv_lhs => arg 2; ext k; rw [← href.telescope k, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := href.assign) (fun i _ => Finset.mem_univ _)]
  congr 1; ext k
  apply Finset.sum_congr rfl
  intro j hj; simp only [Finset.mem_filter] at hj; rw [← hj.2]



/--
[riemannSum_sub_le_modulusOfContinuity_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_sub_le_modulusOfContinuity_mul
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T T' : TaggedPartition a b}
-- given
  (hab : a ≤ b)
  (hf : ContinuousOn f (Icc a b))
  (href : T.IsTaggedRefinement T') :
-- imply
  abs (riemannSum f T - riemannSum f T') ≤ modulusOfContinuity f a b T.toPartition.mesh * (b - a) := by
-- proof
  rw [riemannSum_eq_fiber (f := f) (T := T) (T' := T') href]
  have hdiff : (∑ j : Fin T'.n, f (T.tags (href.assign j)) * (T'.points j.succ - T'.points j.castSucc)) - riemannSum f T' = ∑ j : Fin T'.n, (f (T.tags (href.assign j)) - f (T'.tags j)) * (T'.points j.succ - T'.points j.castSucc) := by
    unfold riemannSum
    rw [← Finset.sum_sub_distrib]
    congr 1; ext j; ring
  rw [hdiff]
  calc
    _ ≤ ∑ j : Fin T'.n, abs ((f (T.tags (href.assign j)) - f (T'.tags j)) * (T'.points j.succ - T'.points j.castSucc)) :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin T'.n, abs (f (T.tags (href.assign j)) - f (T'.tags j)) * (T'.points j.succ - T'.points j.castSucc) := by
      congr 1; ext j
      rw [abs_mul, abs_of_nonneg (Integration.Partition.succ_sub_castSucc_nonneg (P := T'.toPartition) (i := j))]
    _ ≤ ∑ j : Fin T'.n, modulusOfContinuity f a b T.toPartition.mesh * (T'.points j.succ - T'.points j.castSucc) := by
      apply Finset.sum_le_sum; intro j _
      apply mul_le_mul_of_nonneg_right _ (Integration.Partition.succ_sub_castSucc_nonneg (P := T'.toPartition) (i := j))
      refine le_modulusOfContinuity (f := f) (a := a) (b := b) (η := T.toPartition.mesh)
        (x := T.tags (href.assign j)) (y := T'.tags j) hf ?_ ?_ ?_
      · exact Integration.TaggedPartition.tag_mem_Icc (T := T) (i := href.assign j) hab
      · exact Integration.TaggedPartition.tag_mem_Icc (T := T') (i := j) hab
      ·
        set k := href.assign j
        have htk := T.tag_mem k
        have htj := T'.tag_mem j
        have hleft := href.contained_left j
        have hright := href.contained_right j
        refine (abs_le.mpr ?_).trans (Integration.Partition.le_mesh (P := T.toPartition) (i := k))
        exact ⟨by linarith [htk.1, htj.2, hright], by linarith [htj.1, hleft, htk.2]⟩
    _ = modulusOfContinuity f a b T.toPartition.mesh * (b - a) := by
      rw [← Finset.mul_sum, T'.toPartition.sum_sub_eq]


/--
[riemannSum_sub_le_modulusOfContinuity_add_mul_of_commonRefinement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_sub_le_modulusOfContinuity_add_mul_of_commonRefinement
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T₁ T₂ : TaggedPartition a b}
  {T'' : TaggedPartition a b}
-- given
  (hab : a ≤ b)
  (hf : ContinuousOn f (Icc a b))
  (href₁ : T₁.IsTaggedRefinement T'')
  (href₂ : T₂.IsTaggedRefinement T'') :
-- imply
  abs (riemannSum f T₁ - riemannSum f T₂) ≤ (modulusOfContinuity f a b T₁.toPartition.mesh + modulusOfContinuity f a b T₂.toPartition.mesh) * (b - a) := by
-- proof
  have h1 := riemannSum_sub_le_modulusOfContinuity_mul (f := f) (T := T₁) (T' := T'') hab hf href₁
  have h2 := riemannSum_sub_le_modulusOfContinuity_mul (f := f) (T := T₂) (T' := T'') hab hf href₂
  calc
    _ = abs (riemannSum f T₁ - riemannSum f T'' + (riemannSum f T'' - riemannSum f T₂)) := by
      ring
    _ ≤ abs (riemannSum f T₁ - riemannSum f T'') + abs (riemannSum f T'' - riemannSum f T₂) :=
      abs_add_le _ _
    _ = abs (riemannSum f T₁ - riemannSum f T'') + abs (riemannSum f T₂ - riemannSum f T'') := by
      rw [abs_sub_comm (riemannSum f T'') (riemannSum f T₂)]
    _ ≤ modulusOfContinuity f a b T₁.toPartition.mesh * (b - a) + modulusOfContinuity f a b T₂.toPartition.mesh * (b - a) := by
      linarith
    _ = (modulusOfContinuity f a b T₁.toPartition.mesh + modulusOfContinuity f a b T₂.toPartition.mesh) * (b - a) := by
      ring


/--
[telescope_sum_of_embedding](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.telescope_sum_of_embedding
  {a b : ℝ}
  {n'' m : ℕ}
  {pts : Fin (n'' + 1) → ℝ}
  {φ : Fin (m + 1) → Fin (n'' + 1)}
  {assign : Fin n'' → Fin m}
  {k : Fin m}
-- given
  (hφ_strict : StrictMono φ)
  (hassign_spec : ∀ j : Fin n'', (φ (assign j).castSucc).val ≤ j.val ∧ j.val < (φ (assign j).succ).val) :
-- imply
  ∑ j ∈ Finset.univ.filter (fun j => assign j = k), (pts j.succ - pts j.castSucc) = pts (φ k.succ) - pts (φ k.castSucc) := by
-- proof
  have ha : a = a := rfl
  have hb : b = b := rfl
  clear ha hb
  have hfilter_eq : Finset.univ.filter (fun j : Fin n'' => assign j = k) =
    Finset.univ.filter (fun j : Fin n'' => (φ k.castSucc).val ≤ j.val ∧
      j.val < (φ k.succ).val) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    ·
      intro h
      have := hassign_spec j
      rwa [h] at this
    ·
      intro ⟨hleft, hright⟩
      by_contra hne
      have hspec := hassign_spec j
      obtain h | h := Fin.lt_or_lt_of_ne hne
      ·
        have h1 := hφ_strict.monotone (Fin.succ_le_castSucc_iff.mpr h)
        have := hspec.2
        omega
      ·
        have h1 := hφ_strict.monotone (Fin.succ_le_castSucc_iff.mpr h)
        have := hspec.1
        omega
  rw [hfilter_eq]
  set a' := (φ k.castSucc).val; set b' := (φ k.succ).val
  have hab' : a' ≤ b' := (hφ_strict Fin.castSucc_lt_succ).le
  have hb'_lt : b' < n'' + 1 := (φ k.succ).isLt
  let g (i : ℕ) : ℝ := if h : i < n'' + 1 then pts ⟨i, h⟩ else 0
  suffices hsuff : ∀ j ∈ Finset.univ.filter (fun j : Fin n'' => a' ≤ j.val ∧ j.val < b'),
    pts j.succ - pts j.castSucc = g (j.val + 1) - g j.val by
    rw [Finset.sum_congr rfl hsuff]
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin n'' => a' ≤ j.val ∧ j.val < b'),
      (g (↑j + 1) - g ↑j) = ∑ i ∈ Finset.Ico a' b', (g (i + 1) - g i) := by
      refine Finset.sum_nbij (fun j : Fin n'' => j.val) ?_ ?_ ?_ ?_
      ·
        intro j hj
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
      ·
        intro a₁ a₂ b₁ b₂ h
        exact Fin.ext h
      ·
        intro i hi
        refine ⟨⟨i, ?_⟩, ?_, rfl⟩
        ·
          have := (Finset.mem_Ico.mp hi).2
          omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hi⟩
      ·
        intros
        rfl
    rw [hbij, Finset.sum_Ico_sub g hab']
    simp only [g, hb'_lt, Nat.lt_of_le_of_lt hab' hb'_lt, dite_eq_left]
    congr 1
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  simp only [g, show j.val < n'' + 1 by omega,
    show j.val + 1 < n'' + 1 by omega, dite_eq_left]
  congr 1



/--
[TaggedPartition.exists_commonRefinement](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.TaggedPartition.exists_commonRefinement
  {a b : ℝ}
  {T₁ T₂ : TaggedPartition a b}
-- given
  (_ : a ≤ b) :
-- imply
  ∃ T'' : TaggedPartition a b, Nonempty (T₁.IsTaggedRefinement T'') ∧ Nonempty (T₂.IsTaggedRefinement T'') := by
-- proof
  classical
  let S := (Finset.image T₁.points Finset.univ) ∪ (Finset.image T₂.points Finset.univ)
  have ha_mem : a ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, T₁.first⟩)
  have hb_mem : b ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last T₁.n, Finset.mem_univ _, T₁.last⟩)
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
  set n'' := S.card - 1
  have hS_card_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hcard : S.card = n'' + 1 := by omega
  let pts := S.orderEmbOfFin hcard
  have hpts_strict : StrictMono pts := (S.orderEmbOfFin hcard).strictMono
  have hmin : S.min' hS_ne = a := by
    apply le_antisymm (Finset.min'_le _ _ ha_mem)
    apply Finset.le_min'; intro x hx
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
    · linarith [T₁.first, T₁.ordered.monotone (Fin.zero_le i)]
    · linarith [T₂.first, T₂.ordered.monotone (Fin.zero_le i)]
  have hmax : S.max' hS_ne = b := by
    apply le_antisymm
    ·
      apply Finset.max'_le
      intro x hx
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
      · linarith [T₁.last, T₁.ordered.monotone (Fin.le_last i)]
      · linarith [T₂.last, T₂.ordered.monotone (Fin.le_last i)]
    · exact Finset.le_max' _ _ hb_mem
  have hpts_first : pts ⟨0, by omega⟩ = a :=
    (Finset.orderEmbOfFin_zero hcard (by omega)).trans hmin
  have hpts_last : pts (Fin.last n'') = b := by
    have h := Finset.orderEmbOfFin_last hcard (by omega : 0 < n'' + 1)
    have heq : (⟨n'' + 1 - 1, (by omega)⟩ : Fin (n'' + 1)) = Fin.last n'' :=
      Fin.ext (by simp [Fin.last])
    rw [heq] at h; exact h.trans hmax
  let T'' : TaggedPartition a b := {
    n := n''
    points := pts
    ordered := hpts_strict
    first := hpts_first
    last := hpts_last
    tags := fun i => pts i.castSucc
    tag_mem := fun i => ⟨le_refl _, (hpts_strict Fin.castSucc_lt_succ).le⟩
  }
  have hT₁_sub : ∀ i, T₁.points i ∈ S :=
    fun i => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hT₂_sub : ∀ i, T₂.points i ∈ S :=
    fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  let φ₁ : Fin (T₁.n + 1) → Fin (n'' + 1) :=
    fun i => (S.orderIsoOfFin hcard).symm ⟨T₁.points i, hT₁_sub i⟩
  let φ₂ : Fin (T₂.n + 1) → Fin (n'' + 1) :=
    fun i => (S.orderIsoOfFin hcard).symm ⟨T₂.points i, hT₂_sub i⟩
  have hφ₁_strict : StrictMono φ₁ := fun i j hij =>
    (S.orderIsoOfFin hcard).symm.strictMono (Subtype.mk_lt_mk.mpr (T₁.ordered hij))
  have hφ₂_strict : StrictMono φ₂ := fun i j hij =>
    (S.orderIsoOfFin hcard).symm.strictMono (Subtype.mk_lt_mk.mpr (T₂.ordered hij))
  have hφ₁_spec : ∀ i, pts (φ₁ i) = T₁.points i := fun i => by
    have h := Finset.coe_orderIsoOfFin_apply S hcard
      ((S.orderIsoOfFin hcard).symm ⟨T₁.points i, hT₁_sub i⟩)
    simpa [OrderIso.apply_symm_apply] using h.symm
  have hφ₂_spec : ∀ i, pts (φ₂ i) = T₂.points i := fun i => by
    have h := Finset.coe_orderIsoOfFin_apply S hcard
      ((S.orderIsoOfFin hcard).symm ⟨T₂.points i, hT₂_sub i⟩)
    simpa [OrderIso.apply_symm_apply] using h.symm
  have hφ₁_zero : (φ₁ 0).val = 0 := by
    exact congr_arg Fin.val ((S.orderEmbOfFin hcard).injective (((hφ₁_spec 0).trans T₁.first).trans hpts_first.symm))
  have hφ₂_zero : (φ₂ 0).val = 0 := by
    exact congr_arg Fin.val ((S.orderEmbOfFin hcard).injective (((hφ₂_spec 0).trans T₂.first).trans hpts_first.symm))
  have hφ₁_last : (φ₁ (Fin.last T₁.n)).val = n'' := by
    have h1 : pts (φ₁ (Fin.last T₁.n)) = b := (hφ₁_spec _).trans T₁.last
    have h3 := (S.orderEmbOfFin hcard).injective (h1.trans hpts_last.symm)
    have : (Fin.last n'').val = n'' := rfl
    linarith [congr_arg Fin.val h3, this]
  have hφ₂_last : (φ₂ (Fin.last T₂.n)).val = n'' := by
    have h1 : pts (φ₂ (Fin.last T₂.n)) = b := (hφ₂_spec _).trans T₂.last
    have h3 := (S.orderEmbOfFin hcard).injective (h1.trans hpts_last.symm)
    have : (Fin.last n'').val = n'' := rfl
    linarith [congr_arg Fin.val h3, this]
  have mk_assign₁ : ∀ j : Fin n'', ∃ k : Fin T₁.n,
    (φ₁ k.castSucc).val ≤ j.val ∧ j.val < (φ₁ k.succ).val := by
    intro j
    let good := Finset.univ.filter (fun i : Fin (T₁.n + 1) => (φ₁ i).val ≤ j.val)
    have hgood_ne : good.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hlast_not : Fin.last T₁.n ∉ good := by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have := hφ₁_last; have := j.isLt; omega
    set k₀ := good.max' hgood_ne
    have hk₀_mem := Finset.max'_mem good hgood_ne
    have hk₀_le : (φ₁ k₀).val ≤ j.val := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_lt_last : k₀ < Fin.last T₁.n := by
      obtain h | h := lt_or_eq_of_le (Fin.le_last k₀)
      · exact h
      · exact absurd (h ▸ hk₀_mem) hlast_not
    have hk₀_val_lt : k₀.val < T₁.n := by simp [Fin.lt_def, Fin.last] at hk₀_lt_last; exact hk₀_lt_last
    refine ⟨⟨k₀.val, hk₀_val_lt⟩, ?_, ?_⟩
    ·
      have : (⟨k₀.val, hk₀_val_lt⟩ : Fin T₁.n).castSucc = k₀ := Fin.ext rfl
      rwa [this]
    ·
      have hsucc_eq : (⟨k₀.val, hk₀_val_lt⟩ : Fin T₁.n).succ = ⟨k₀.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.succ])
      rw [hsucc_eq]
      have hsucc_not : (⟨k₀.val + 1, (by omega : k₀.val + 1 < T₁.n + 1)⟩ : Fin (T₁.n + 1)) ∉ good := by
        intro hmem
        have hle := Finset.le_max' good _ hmem
        simp [Fin.le_def] at hle; omega
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsucc_not
      exact hsucc_not
  have mk_assign₂ : ∀ j : Fin n'', ∃ k : Fin T₂.n,
    (φ₂ k.castSucc).val ≤ j.val ∧ j.val < (φ₂ k.succ).val := by
    intro j
    let good := Finset.univ.filter (fun i : Fin (T₂.n + 1) => (φ₂ i).val ≤ j.val)
    have hgood_ne : good.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hlast_not : Fin.last T₂.n ∉ good := by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have := hφ₂_last; have := j.isLt; omega
    set k₀ := good.max' hgood_ne
    have hk₀_mem := Finset.max'_mem good hgood_ne
    have hk₀_le : (φ₂ k₀).val ≤ j.val := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_lt_last : k₀ < Fin.last T₂.n := by
      obtain h | h := lt_or_eq_of_le (Fin.le_last k₀)
      · exact h
      · exact absurd (h ▸ hk₀_mem) hlast_not
    have hk₀_val_lt : k₀.val < T₂.n := by simp [Fin.lt_def, Fin.last] at hk₀_lt_last; exact hk₀_lt_last
    refine ⟨⟨k₀.val, hk₀_val_lt⟩, ?_, ?_⟩
    ·
      have : (⟨k₀.val, hk₀_val_lt⟩ : Fin T₂.n).castSucc = k₀ := Fin.ext rfl
      rwa [this]
    ·
      have hsucc_eq : (⟨k₀.val, hk₀_val_lt⟩ : Fin T₂.n).succ = ⟨k₀.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.succ])
      rw [hsucc_eq]
      have hsucc_not : (⟨k₀.val + 1, (by omega : k₀.val + 1 < T₂.n + 1)⟩ : Fin (T₂.n + 1)) ∉ good := by
        intro hmem
        have hle := Finset.le_max' good _ hmem
        simp [Fin.le_def] at hle; omega
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hsucc_not
      exact hsucc_not
  let assign₁ (j : Fin n'') : Fin T₁.n := (mk_assign₁ j).choose
  let assign₂ (j : Fin n'') : Fin T₂.n := (mk_assign₂ j).choose
  have hassign₁_spec : ∀ j, (φ₁ (assign₁ j).castSucc).val ≤ j.val ∧
    j.val < (φ₁ (assign₁ j).succ).val := fun j => (mk_assign₁ j).choose_spec
  have hassign₂_spec : ∀ j, (φ₂ (assign₂ j).castSucc).val ≤ j.val ∧
    j.val < (φ₂ (assign₂ j).succ).val := fun j => (mk_assign₂ j).choose_spec
  refine ⟨T'', ⟨?_⟩, ⟨?_⟩⟩
  ·
    refine ⟨assign₁, ?_, ?_, ?_⟩
    ·
      intro j
      rw [← hφ₁_spec (assign₁ j).castSucc]
      exact hpts_strict.monotone (hassign₁_spec j).1
    ·
      intro j
      rw [← hφ₁_spec (assign₁ j).succ]
      exact hpts_strict.monotone (Nat.lt_iff_add_one_le.mp (hassign₁_spec j).2)
    ·
      intro k
      show ∑ j ∈ Finset.univ.filter (fun j => assign₁ j = k),
        (pts j.succ - pts j.castSucc) = T₁.points k.succ - T₁.points k.castSucc
      rw [← hφ₁_spec k.succ, ← hφ₁_spec k.castSucc]
      exact telescope_sum_of_embedding (a := a) (b := b) (pts := pts) (φ := φ₁) (assign := assign₁) (k := k)
        hφ₁_strict hassign₁_spec
  ·
    refine ⟨assign₂, ?_, ?_, ?_⟩
    ·
      intro j
      rw [← hφ₂_spec (assign₂ j).castSucc]
      exact hpts_strict.monotone (hassign₂_spec j).1
    ·
      intro j
      rw [← hφ₂_spec (assign₂ j).succ]
      exact hpts_strict.monotone (Nat.lt_iff_add_one_le.mp (hassign₂_spec j).2)
    ·
      intro k
      show ∑ j ∈ Finset.univ.filter (fun j => assign₂ j = k),
        (pts j.succ - pts j.castSucc) = T₂.points k.succ - T₂.points k.castSucc
      rw [← hφ₂_spec k.succ, ← hφ₂_spec k.castSucc]
      exact telescope_sum_of_embedding (a := a) (b := b) (pts := pts) (φ := φ₂) (assign := assign₂) (k := k)
        hφ₂_strict hassign₂_spec



/--
[riemannSum_sub_le_modulusOfContinuity_add_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_sub_le_modulusOfContinuity_add_mul
  {a b : ℝ}
  {f : ℝ → ℝ}
  {T₁ T₂ : TaggedPartition a b}
-- given
  (hab : a ≤ b)
  (hf : ContinuousOn f (Icc a b)) :
-- imply
  abs (riemannSum f T₁ - riemannSum f T₂) ≤ (modulusOfContinuity f a b T₁.toPartition.mesh + modulusOfContinuity f a b T₂.toPartition.mesh) * (b - a) := by
-- proof
  obtain ⟨T'', ⟨href₁⟩, ⟨href₂⟩⟩ := TaggedPartition.exists_commonRefinement (T₁ := T₁) (T₂ := T₂) hab
  exact riemannSum_sub_le_modulusOfContinuity_add_mul_of_commonRefinement
    (f := f) (T₁ := T₁) (T₂ := T₂) (T'' := T'') hab hf href₁ href₂



/--
[riemannSum_cauchySeq_of_mesh_tendsto](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_cauchySeq_of_mesh_tendsto
  {f : ℝ → ℝ}
  {a b : ℝ}
  {T : ℕ → TaggedPartition a b}
-- given
  (hab_lt : a < b)
  (hf : ContinuousOn f (Icc a b))
  (hmesh : Filter.Tendsto (fun r => (T r).toPartition.mesh) Filter.atTop (𝓝 0)) :
-- imply
  CauchySeq (fun r => riemannSum f (T r)) := by
-- proof
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hmod := modulusOfContinuity_tendsto_zero (f := f) (a := a) (b := b) (le_of_lt hab_lt) hf
  rw [Metric.tendsto_nhdsWithin_nhds] at hmod
  have hba_pos : (0 : ℝ) < b - a := sub_pos.mpr hab_lt
  have hε' : (0 : ℝ) < ε / (2 * (b - a)) := div_pos hε (mul_pos two_pos hba_pos)
  obtain ⟨δ, hδ, hmod_bound⟩ := hmod (ε / (2 * (b - a))) hε'
  rw [Metric.tendsto_atTop] at hmesh
  obtain ⟨N, hN⟩ := hmesh δ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hbound := riemannSum_sub_le_modulusOfContinuity_add_mul
    (f := f) (T₁ := T m) (T₂ := T n) (le_of_lt hab_lt) hf
  have hmesh_m_pos : (0 : ℝ) < (T m).toPartition.mesh :=
    Integration.Partition.mesh_pos_of_lt (P := (T m).toPartition) hab_lt
  have hmesh_m_lt : (T m).toPartition.mesh < δ := by
    have := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_m_pos.le] at this
  have hmod_m := hmod_bound (mem_Ioi.mpr hmesh_m_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmesh_m_pos])
  have hmesh_n_pos : (0 : ℝ) < (T n).toPartition.mesh :=
    Integration.Partition.mesh_pos_of_lt (P := (T n).toPartition) hab_lt
  have hmesh_n_lt : (T n).toPartition.mesh < δ := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_n_pos.le] at this
  have hmod_n := hmod_bound (mem_Ioi.mpr hmesh_n_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmesh_n_pos])
  rw [Real.dist_eq, sub_zero] at hmod_m hmod_n
  calc
    _ ≤ (modulusOfContinuity f a b (T m).toPartition.mesh + modulusOfContinuity f a b (T n).toPartition.mesh) * (b - a) := hbound
    _ ≤ (abs (modulusOfContinuity f a b (T m).toPartition.mesh) + abs (modulusOfContinuity f a b (T n).toPartition.mesh)) * (b - a) := by
      apply mul_le_mul_of_nonneg_right _ hba_pos.le
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ < (ε / (2 * (b - a)) + ε / (2 * (b - a))) * (b - a) := by
      apply mul_lt_mul_of_pos_right _ hba_pos
      exact add_lt_add hmod_m hmod_n
    _ = ε := by field_simp; ring



/--
[riemannSum_sub_tendsto_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemannSum_sub_tendsto_zero
  {f : ℝ → ℝ}
  {a b : ℝ}
  {T₁ T₂ : ℕ → TaggedPartition a b}
-- given
  (hab_lt : a < b)
  (hf : ContinuousOn f (Icc a b))
  (hmesh₁ : Filter.Tendsto (fun r => (T₁ r).toPartition.mesh) Filter.atTop (𝓝 0))
  (hmesh₂ : Filter.Tendsto (fun r => (T₂ r).toPartition.mesh) Filter.atTop (𝓝 0)) :
-- imply
  Filter.Tendsto (fun r => riemannSum f (T₁ r) - riemannSum f (T₂ r)) Filter.atTop (𝓝 0) := by
-- proof
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmod := modulusOfContinuity_tendsto_zero (f := f) (a := a) (b := b) (le_of_lt hab_lt) hf
  rw [Metric.tendsto_nhdsWithin_nhds] at hmod
  have hba_pos : (0 : ℝ) < b - a := sub_pos.mpr hab_lt
  have hε' : (0 : ℝ) < ε / (2 * (b - a)) := div_pos hε (mul_pos two_pos hba_pos)
  obtain ⟨δ, hδ, hmod_bound⟩ := hmod (ε / (2 * (b - a))) hε'
  rw [Metric.tendsto_atTop] at hmesh₁ hmesh₂
  obtain ⟨N₁, hN₁⟩ := hmesh₁ δ hδ
  obtain ⟨N₂, hN₂⟩ := hmesh₂ δ hδ
  refine ⟨max N₁ N₂, fun r hr => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hr₁ : N₁ ≤ r := le_of_max_le_left hr
  have hr₂ : N₂ ≤ r := le_of_max_le_right hr
  have hbound := riemannSum_sub_le_modulusOfContinuity_add_mul (f := f) (T₁ := T₁ r) (T₂ := T₂ r)
    (le_of_lt hab_lt) hf
  have hmesh₁_pos : (0 : ℝ) < (T₁ r).toPartition.mesh :=
    Integration.Partition.mesh_pos_of_lt (P := (T₁ r).toPartition) hab_lt
  have hmesh₁_lt : (T₁ r).toPartition.mesh < δ := by
    have := hN₁ r hr₁
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh₁_pos.le] at this
  have hmod₁ := hmod_bound (mem_Ioi.mpr hmesh₁_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmesh₁_pos])
  have hmesh₂_pos : (0 : ℝ) < (T₂ r).toPartition.mesh :=
    Integration.Partition.mesh_pos_of_lt (P := (T₂ r).toPartition) hab_lt
  have hmesh₂_lt : (T₂ r).toPartition.mesh < δ := by
    have := hN₂ r hr₂
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh₂_pos.le] at this
  have hmod₂ := hmod_bound (mem_Ioi.mpr hmesh₂_pos) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hmesh₂_pos])
  rw [Real.dist_eq, sub_zero] at hmod₁ hmod₂
  calc
    _ ≤ (modulusOfContinuity f a b (T₁ r).toPartition.mesh + modulusOfContinuity f a b (T₂ r).toPartition.mesh) * (b - a) := hbound
    _ ≤ (abs (modulusOfContinuity f a b (T₁ r).toPartition.mesh) + abs (modulusOfContinuity f a b (T₂ r).toPartition.mesh)) * (b - a) := by
      apply mul_le_mul_of_nonneg_right _ hba_pos.le
      exact add_le_add (le_abs_self _) (le_abs_self _)
    _ < (ε / (2 * (b - a)) + ε / (2 * (b - a))) * (b - a) := by
      apply mul_lt_mul_of_pos_right _ hba_pos
      exact add_lt_add hmod₁ hmod₂
    _ = ε := by field_simp; ring



/--
[riemann_integral_convergence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Integration/ModulusContinuity.lean)
-/
public abbrev Integration.riemann_integral_convergence
  {f : ℝ → ℝ}
  {a b : ℝ}
-- given
  (hab : a ≤ b)
  (hf : ContinuousOn f (Icc a b)) :
-- imply
  ∃ I : ℝ, ∀ T : ℕ → TaggedPartition a b, Filter.Tendsto (fun r => (T r).toPartition.mesh) Filter.atTop (𝓝 0) → Filter.Tendsto (fun r => riemannSum f (T r)) Filter.atTop (𝓝 I) := by
-- proof
  obtain rfl | hab_lt := hab.eq_or_lt
  ·
    refine ⟨0, fun T _ => ?_⟩
    have hzero : ∀ r, riemannSum f (T r) = 0 := by
      intro r
      apply riemannSum_eq_zero_of_n_eq_zero (f := f) (T := T r)
      by_contra h
      have hpos : 0 < (T r).n := Nat.pos_of_ne_zero h
      have h0lt : (0 : Fin ((T r).n + 1)) < Fin.last (T r).n := by
        simp [Fin.lt_def]; omega
      have := (T r).ordered h0lt
      linarith [(T r).first, (T r).last]
    simp_rw [hzero]
    exact tendsto_const_nhds
  ·
    have hCauchy : ∀ T : ℕ → TaggedPartition a b,
      Filter.Tendsto (fun r => (T r).toPartition.mesh) Filter.atTop (𝓝 0) →
      ∃ I : ℝ, Filter.Tendsto (fun r => riemannSum f (T r)) Filter.atTop (𝓝 I) :=
      fun T hmesh => ⟨_, (riemannSum_cauchySeq_of_mesh_tendsto (f := f) (a := a) (b := b) (T := T) hab_lt hf hmesh).tendsto_limUnder⟩
    have hUniq (T₁ T₂ : ℕ → TaggedPartition a b)
      (hmesh₁ : Filter.Tendsto (fun r => (T₁ r).toPartition.mesh) Filter.atTop (𝓝 0))
      (hmesh₂ : Filter.Tendsto (fun r => (T₂ r).toPartition.mesh) Filter.atTop (𝓝 0))
      (I₁ I₂ : ℝ)
      (hI₁ : Filter.Tendsto (fun r => riemannSum f (T₁ r)) Filter.atTop (𝓝 I₁))
      (hI₂ : Filter.Tendsto (fun r => riemannSum f (T₂ r)) Filter.atTop (𝓝 I₂)) :
      I₁ = I₂ := by
      have hdiff := riemannSum_sub_tendsto_zero (f := f) (a := a) (b := b) (T₁ := T₁) (T₂ := T₂) hab_lt hf hmesh₁ hmesh₂
      have hlim : Filter.Tendsto (fun r => riemannSum f (T₁ r) - riemannSum f (T₂ r))
        Filter.atTop (𝓝 (I₁ - I₂)) :=
        hI₁.sub hI₂
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim hdiff)
    obtain h | h := Classical.em (∃ T₀ : ℕ → TaggedPartition a b,
      Filter.Tendsto (fun r => (T₀ r).toPartition.mesh) Filter.atTop (𝓝 0))
    ·
      obtain ⟨T₀, hmesh₀⟩ := h
      obtain ⟨I, hI⟩ := hCauchy T₀ hmesh₀
      exact ⟨I, fun T hmesh => by
        obtain ⟨I', hI'⟩ := hCauchy T hmesh
        have heq := hUniq T₀ T hmesh₀ hmesh I I' hI hI'
        rwa [heq]⟩
    ·
      exact ⟨0, fun T hmesh => absurd ⟨T, hmesh⟩ h⟩


-- created on 2026-10-23
-- updated on 2026-12-22
