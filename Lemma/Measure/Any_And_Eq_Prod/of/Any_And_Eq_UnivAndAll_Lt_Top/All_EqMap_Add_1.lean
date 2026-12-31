import Mathlib
import Initialize.Tactic.Attr.Basic
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal


/--
[MeasureTheory_Measure_exists_eq_prod_of_forall_map_add_left](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_MeasureTheory_Measure_exists_eq_prod_of_forall_map_add_left.lean)
-/

noncomputable def slice
  {G : Type*}
  [MeasurableSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (ρ : Measure (G × Y)) (B : Set Y) : Measure G :=
  (ρ.restrict (univ ×ˢ B)).map Prod.fst

private lemma  slice_apply
  {G : Type*}
  [MeasurableSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (ρ : Measure (G × Y)) (B : Set Y) {E : Set G} (h₀ : MeasurableSet E) :
  slice ρ B E = ρ (E ×ˢ B) := by
  rw [slice, map_apply measurable_fst h₀, restrict_apply (measurable_fst h₀)]
  congr 1
  ext ⟨x, y⟩
  simp

private lemma  slice_isAddLeftInvariant
  {G : Type*}
  [AddGroup G]
  [TopologicalSpace G]
  [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]
  [SecondCountableTopology G]
  [MeasurableSpace G]
  [BorelSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (ρ : Measure (G × Y)) (B : Set Y) (h₁ : MeasurableSet B)
  (h₂ : ∀ a : G, ρ.map (fun p : G × Y => (a + p.1, p.2)) = ρ) :
  (slice ρ B).IsAddLeftInvariant := by
  refine ⟨fun a => ?_⟩
  ext E h₀
  rw [map_apply (measurable_const_add a) h₀, slice_apply ρ B h₀,
    slice_apply ρ B (measurable_const_add a h₀)]
  have hT : Measurable (fun p : G × Y => (a + p.1, p.2)) :=
    (measurable_const_add a).prodMap measurable_id
  have h := congrArg (fun ν : Measure (G × Y) => ν (E ×ˢ B)) (h₂ a)
  beta_reduce at h
  rw [map_apply hT (h₀.prod h₁)] at h
  convert h using 2
  first | rfl | (ext ⟨x, y⟩; simp [Set.mem_prod, Set.mem_preimage])

private lemma  slice_isFiniteMeasureOnCompacts
  {G : Type*}
  [AddGroup G]
  [TopologicalSpace G]
  [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]
  [SecondCountableTopology G]
  [MeasurableSpace G]
  [BorelSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (ρ : Measure (G × Y)) (B : Set Y)
  (h₃ : ∀ K : Set G, IsCompact K → ρ (K ×ˢ B) < ⊤) :
  IsFiniteMeasureOnCompacts (slice ρ B) := by
  refine ⟨fun K hK => ?_⟩
  refine (measure_mono subset_closure).trans_lt ?_
  rw [slice_apply ρ B isClosed_closure.measurableSet]
  exact h₃ (closure K) hK.closure

private lemma  slice_eq_smul
  {G : Type*}
  [AddGroup G]
  [TopologicalSpace G]
  [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]
  [SecondCountableTopology G]
  [MeasurableSpace G]
  [BorelSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (μ : Measure G) [μ.IsAddHaarMeasure] (ρ : Measure (G × Y))
  (h₂ : ∀ a : G, ρ.map (fun p : G × Y => (a + p.1, p.2)) = ρ)
  (K₀ : Set G) (h₄ : MeasurableSet K₀) (h₅ : μ K₀ ≠ 0) (h₆ : μ K₀ ≠ ⊤)
  (B : Set Y) (h₁ : MeasurableSet B) (h₃ : ∀ K : Set G, IsCompact K → ρ (K ×ˢ B) < ⊤) :
  slice ρ B = (ρ (K₀ ×ˢ B) / μ K₀) • μ := by
  have := slice_isAddLeftInvariant ρ B h₁ h₂
  have := slice_isFiniteMeasureOnCompacts ρ B h₃
  have huniq := isAddLeftInvariant_eq_smul (slice ρ B) μ
  set c := (slice ρ B).addHaarScalarFactor μ with hc
  have huniq' : slice ρ B = (c : ENNReal) • μ := by
    rw [huniq]
    exact Measure.ext fun s _ => by simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
  have hval : ρ (K₀ ×ˢ B) = c * μ K₀ := by
    have := congrArg (fun ν : Measure G => ν K₀) huniq'
    simp only [Measure.smul_apply, smul_eq_mul] at this
    rwa [slice_apply ρ B h₄] at this
  have hc' : (c : ENNReal) = ρ (K₀ ×ˢ B) / μ K₀ := by
    rw [hval, ENNReal.mul_div_cancel_right h₅ h₆]
  rw [huniq', hc']

private lemma  rect_of_admissible
  {G : Type*}
  [AddGroup G]
  [TopologicalSpace G]
  [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]
  [SecondCountableTopology G]
  [MeasurableSpace G]
  [BorelSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (μ : Measure G) [μ.IsAddHaarMeasure] (ρ : Measure (G × Y))
  (h₂ : ∀ a : G, ρ.map (fun p : G × Y => (a + p.1, p.2)) = ρ)
  (K₀ : Set G) (h₄ : MeasurableSet K₀) (h₅ : μ K₀ ≠ 0) (h₆ : μ K₀ ≠ ⊤)
  (B : Set Y) (h₁ : MeasurableSet B) (h₃ : ∀ K : Set G, IsCompact K → ρ (K ×ˢ B) < ⊤)
  (E : Set G) (h₀ : MeasurableSet E) :
  ρ (E ×ˢ B) = μ E * (ρ (K₀ ×ˢ B) / μ K₀) := by
  have h := congrArg (fun ν : Measure G => ν E) (slice_eq_smul μ ρ h₂ K₀ h₄ h₅ h₆ B h₁ h₃)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [slice_apply ρ B h₀] at h
  rw [h, mul_comm]

private lemma  exists_eq_prod_of_forall_map_add_left
  {G : Type*}
  [AddGroup G]
  [TopologicalSpace G]
  [IsTopologicalAddGroup G]
  [LocallyCompactSpace G]
  [SecondCountableTopology G]
  [MeasurableSpace G]
  [BorelSpace G]
  {Y : Type*}
  [MeasurableSpace Y]
  (μ : Measure G) [μ.IsAddHaarMeasure]
  (ρ : Measure (G × Y))
  (h₂ : ∀ a : G, ρ.map (fun p : G × Y => (a + p.1, p.2)) = ρ)
  (h₇ : ∃ B : ℕ → Set Y, (∀ n, MeasurableSet (B n)) ∧ (⋃ n, B n) = univ ∧
    ∀ n (K : Set G), IsCompact K → ρ (K ×ˢ B n) < ⊤) :
  ∃ σ : Measure Y, SigmaFinite σ ∧ ρ = μ.prod σ := by
  classical
  obtain ⟨B, hBm, hBU, h₃⟩ := h₇
  obtain ⟨K₀, hK₀n, hK₀, hK₀cl⟩ := exists_mem_nhds_isCompact_isClosed (0 : G)
  have h₄ : MeasurableSet K₀ := hK₀cl.measurableSet
  have h₅ : μ K₀ ≠ 0 := (Measure.measure_pos_of_mem_nhds μ hK₀n).ne'
  have h₆ : μ K₀ ≠ ⊤ := hK₀.measure_lt_top.ne
  set σ : Measure Y := (μ K₀)⁻¹ • (ρ.restrict (K₀ ×ˢ univ)).map Prod.snd with hσ
  have hσapp : ∀ C : Set Y, MeasurableSet C → σ C = ρ (K₀ ×ˢ C) / μ K₀ := by
    intro C hC
    rw [hσ, Measure.smul_apply, map_apply measurable_snd hC, restrict_apply (measurable_snd hC),
      smul_eq_mul, ENNReal.div_eq_inv_mul]
    congr 2
    ext ⟨x, y⟩
    simp [and_comm]
  set D : ℕ → Set Y := disjointed B with hD
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hBm
  have hDsub : ∀ n, D n ⊆ B n := fun n => disjointed_le B n
  have hDU : (⋃ n, D n) = univ := by rw [hD, iUnion_disjointed, hBU]
  have hDdisj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
  have hrect : ∀ (E : Set G) (C : Set Y), MeasurableSet E → MeasurableSet C →
      ρ (E ×ˢ C) = μ E * σ C := by
    intro E C h₀ hC
    have hCn : ∀ n, ρ (E ×ˢ (C ∩ D n)) = μ E * σ (C ∩ D n) := by
      intro n
      have hfinn : ∀ K : Set G, IsCompact K → ρ (K ×ˢ (C ∩ D n)) < ⊤ := fun K hK =>
        lt_of_le_of_lt (measure_mono (prod_mono le_rfl (inter_subset_right.trans (hDsub n))))
          (h₃ n K hK)
      rw [rect_of_admissible μ ρ h₂ K₀ h₄ h₅ h₆ (C ∩ D n) (hC.inter (hDm n)) hfinn E h₀,
        hσapp _ (hC.inter (hDm n))]
    have hCU : C = ⋃ n, C ∩ D n := by rw [← inter_iUnion, hDU, inter_univ]
    have hdisj2 : Pairwise (Function.onFun Disjoint fun n => C ∩ D n) := fun i j hij =>
      (hDdisj hij).mono inter_subset_right inter_subset_right
    have hdisj1 : Pairwise (Function.onFun Disjoint fun n => E ×ˢ (C ∩ D n)) := fun i j hij =>
      Set.disjoint_prod.mpr (Or.inr (hdisj2 hij))
    have hEC : E ×ˢ C = ⋃ n, E ×ˢ (C ∩ D n) := by
      conv_lhs => rw [hCU]
      rw [prod_iUnion]
    have hσC : σ C = ∑' n, σ (C ∩ D n) := by
      conv_lhs => rw [hCU]
      exact measure_iUnion hdisj2 (fun n => hC.inter (hDm n))
    rw [hEC, measure_iUnion hdisj1 (fun n => h₀.prod (hC.inter (hDm n))), hσC, ← ENNReal.tsum_mul_left]
    exact tsum_congr hCn
  have hσfin : SigmaFinite σ := by
    refine ⟨⟨{ set := B, set_mem := fun _ => trivial, finite := fun n => ?_, spanning := hBU }⟩⟩
    rw [hσapp _ (hBm n)]
    exact ENNReal.div_lt_top (h₃ n K₀ hK₀).ne h₅
  have := hσfin
  exact ⟨σ, hσfin, (Measure.prod_eq hrect).symm⟩
@[path]
private lemma main
  [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
  {μ : MeasureTheory.Measure G} [μ.IsAddHaarMeasure]
  {ρ : MeasureTheory.Measure (G × Y)}
-- given
  (h₂ : ∀ a : G, ρ.map (fun p : G × Y => (a + p.1, p.2)) = ρ)
  (h₇ : ∃ B : ℕ → Set Y, (∀ n, MeasurableSet (B n)) ∧ (⋃ n, B n) = Set.univ ∧ ∀ n (K : Set G), IsCompact K → ρ (K ×ˢ B n) < ⊤) :
-- imply
  ∃ σ : MeasureTheory.Measure Y, MeasureTheory.SigmaFinite σ ∧ ρ = μ.prod σ :=
-- proof
  exists_eq_prod_of_forall_map_add_left μ ρ h₂ h₇


-- created on 2026-10-23
-- updated on 2026-12-31
