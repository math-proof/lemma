module
import all Def.Geometry.Manifold.CollarNeighborhood.Part12
import all Def.Geometry.Manifold.CollarNeighborhood.Part11
import all Def.Geometry.Manifold.CollarNeighborhood.Part38
import all Def.Geometry.Manifold.CollarNeighborhood.Part39
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.PartitionOfUnity
public import Def.Geometry.Manifold.CollarNeighborhood.Part39


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/CollarNeighborhood.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
/-!
# Collar neighborhoods of smooth manifold boundaries

This file proves that the boundary of a Hausdorff second-countable smooth manifold modeled on a
Euclidean half-space admits a topological collar neighborhood.
-/
noncomputable section

open Filter Function Manifold Set WithLp

open scoped ContDiff Manifold Topology

namespace MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted

private theorem collarBoundary_isClosed
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M] :
    IsClosed (ModelWithCorners.boundary (I := 𝓡∂ n) M) := by
  exact ModelWithCorners.isClosed_boundary (I := 𝓡∂ n) (n := (⊤ : ℕ∞)) (by simp)

/-- A Hausdorff second-countable finite-dimensional manifold is paracompact. -/
private theorem collarParacompactSpace
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M] [T2Space M] [SecondCountableTopology M] :
    ParacompactSpace M := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  infer_instance

/-- The closed boundary subtype is paracompact. -/
private theorem collarBoundaryParacompactSpace
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M] [T2Space M] [SecondCountableTopology M] :
    ParacompactSpace (collarBoundary (n := n) (M := M)) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
  let _ : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  let _ : ParacompactSpace M := collarParacompactSpace (n := n) (M := M)
  exact (collarBoundary_isClosed (n := n) (M := M)).isClosedEmbedding_subtypeVal.paracompactSpace

private theorem collarLocalDataShrink
    {X : Type*} [TopologicalSpace X] {A : Set X}
    [LocallyCompactSpace A] [RegularSpace A]
    (d : collarLocalData X A) (a : A) (ha : a ∈ d.carrier) :
    ∃ e : collarLocalData X A, a ∈ e.carrier ∧ IsCompact (closure e.carrier) := by
  obtain ⟨V, hVopen, haV, hVd, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton d.isOpen_carrier
      (singleton_subset_iff.mpr ha)
  exact ⟨collarLocalDataRestrict d V hVopen (subset_closure.trans hVd),
    haV (mem_singleton a), hVcompact⟩

private theorem collarExistsGluingCover
    {X : Type*} [TopologicalSpace X] {A : Set X}
    [Nonempty A] [LindelofSpace A] [LocallyCompactSpace A] [RegularSpace A]
    [NormalSpace A] [ParacompactSpace A]
    (hlocal : ∀ a : A, ∃ d : collarLocalData X A, a ∈ d.carrier) :
    Nonempty (collarGluingCover X A) := by
  choose d hd using hlocal
  choose e he hcompact using fun a ↦ collarLocalDataShrink (d a) a (hd a)
  have hcover : (Set.univ : Set A) ⊆ ⋃ a, (e a).carrier := by
    intro a ha
    exact mem_iUnion.2 ⟨a, he a⟩
  obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun a ↦ (e a).carrier) (fun a ↦ (e a).isOpen_carrier) hcover
  let data : ℕ → collarLocalData X A := fun k ↦ e (f k)
  have hdataCover : (Set.univ : Set A) ⊆ ⋃ k, (data k).carrier := by
    simpa [data] using hf
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun k ↦ (data k).carrier) (fun k ↦ (data k).isOpen_carrier) hdataCover
  exact ⟨
    { data := data
      compact_closure := fun k ↦ hcompact (f k)
      cover := hdataCover
      weight := ρ
      subordinate := hρ }⟩

private theorem collarStageHomeomorph_apply_val
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) (m : ℕ) (x : X) :
    (collarStageHomeomorph hA g m x).val =
      collarPartialPush hA g m (collarExternalBase A x) := by
  rfl

private theorem collarExistsTubeHeight
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (d : collarLocalData X A) (K : Set A) (hK : IsCompact K)
    (hKd : K ⊆ d.carrier) (V : Set X) (hV : IsOpen V)
    (hbase : ∀ (a : d.carrier), a.val ∈ K → d.map (a, ⟨0, by simp⟩) ∈ V) :
    ∃ (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1),
      ∀ (a : d.carrier), a.val ∈ K → ∀ t : Set.Ico (0 : ℝ) 1,
        d.map (a, collarScaleIco δ hδ₀ hδ₁ t) ∈ V := by
  let K' : Set d.carrier := Subtype.val ⁻¹' K
  have hKrange : K ⊆ range (Subtype.val : d.carrier → A) := by
    intro a ha
    exact ⟨⟨a, hKd ha⟩, rfl⟩
  have hK' : IsCompact K' := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [image_preimage_eq_inter_range, inter_eq_left.mpr hKrange]
    exact hK
  let P : Set (d.carrier × Set.Ico (0 : ℝ) 1) := d.map ⁻¹' V
  have hPopen : IsOpen P := hV.preimage d.isOpenEmbedding_map.continuous
  have hPpoint (a : d.carrier) (ha : a ∈ K') :
      P ∈ SProd.sprod (nhds a) (nhds (⟨0, by simp⟩ : Set.Ico (0 : ℝ) 1)) := by
    rw [← nhds_prod_eq]
    apply hPopen.mem_nhds
    exact hbase a ha
  have hPprod :
      P ∈ SProd.sprod (nhdsSet K') (nhds (⟨0, by simp⟩ : Set.Ico (0 : ℝ) 1)) :=
    hK'.mem_nhdsSet_prod_of_forall hPpoint
  obtain ⟨U, hU, T, hT, hUT⟩ := Filter.mem_prod_iff.mp hPprod
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ₀ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  refine ⟨δ, hδ₀, hδ₁, ?_⟩
  intro a ha t
  apply hUT
  constructor
  · exact mem_of_mem_nhds ((mem_nhdsSet_iff_forall.mp hU) a ha)
  · apply hεT
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
    change |δ * t.val| < ε
    rw [abs_of_nonneg (mul_nonneg hδ₀.le t.property.1)]
    exact (mul_lt_of_lt_one_right hδ₀ t.property.2).trans hδε

private theorem collarExistsControlledCover
    {X : Type*} [TopologicalSpace X] {A : Set X}
    [ParacompactSpace X] [NormalSpace A] [ParacompactSpace A]
    (hA : IsClosed A) (g : collarGluingCover X A) :
    Nonempty (collarControlledCover X A) := by
  choose O hOopen hOpre using fun k ↦
    isOpen_induced_iff.mp (g.data k).isOpen_carrier
  have hOcover : A ⊆ ⋃ k, O k := by
    intro x hx
    let a : A := ⟨x, hx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (g.cover (mem_univ a))
    apply mem_iUnion.2 ⟨k, ?_⟩
    have : a ∈ Subtype.val ⁻¹' O k := hOpre k ▸ hk
    exact this
  obtain ⟨V, hVopen, hVcover, hVfinite, hVO⟩ :=
    precise_refinement_set hA O hOopen hOcover
  let W : ℕ → Set A := fun k ↦ Subtype.val ⁻¹' V k
  have hWopen (k : ℕ) : IsOpen (W k) :=
    (hVopen k).preimage continuous_subtype_val
  have hWsub (k : ℕ) : W k ⊆ (g.data k).carrier := by
    intro a ha
    have : a ∈ Subtype.val ⁻¹' O k := hVO k ha
    rwa [hOpre k] at this
  let data : ℕ → collarLocalData X A := fun k ↦
    collarLocalDataRestrict (g.data k) (W k) (hWopen k) (hWsub k)
  have hdataCover : (Set.univ : Set A) ⊆ ⋃ k, (data k).carrier := by
    intro a ha
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hVcover a.property)
    exact mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun k ↦ (data k).carrier) (fun k ↦ (data k).isOpen_carrier) hdataCover
  exact ⟨
    { data := data
      compact_closure := fun k ↦ (g.compact_closure k).of_isClosed_subset isClosed_closure
        (closure_mono (hWsub k))
      cover := hdataCover
      ambient := V
      ambient_open := hVopen
      ambient_locallyFinite := hVfinite
      carrier_to_ambient := fun k a ha ↦ ha
      weight := ρ
      subordinate := hρ }⟩

private theorem collarControlledCover_compact_tsupport
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarControlledCover X A) (k : ℕ) : IsCompact (tsupport (g.weight k)) := by
  exact (g.compact_closure k).of_isClosed_subset isClosed_closure
    ((g.subordinate k).trans subset_closure)

private theorem collarPrepareCover
    {X : Type*} [TopologicalSpace X] {A : Set X}
    (g : collarControlledCover X A) : Nonempty (collarPreparedCover X A) := by
  have hbase (k : ℕ) (a : (g.data k).carrier)
      (ha : a.val ∈ tsupport (g.weight k)) :
      (g.data k).map (a, ⟨0, by simp⟩) ∈ g.ambient k := by
    rw [(g.data k).map_zero]
    exact g.carrier_to_ambient k a.val (g.subordinate k ha)
  choose δ hδ₀ hδ₁ htube using fun k ↦
    collarExistsTubeHeight (g.data k) (tsupport (g.weight k))
      (collarControlledCover_compact_tsupport g k) (g.subordinate k)
      (g.ambient k) (g.ambient_open k) (hbase k)
  let data : ℕ → collarLocalData X A := fun k ↦
    collarLocalDataScale (g.data k) (δ k) (hδ₀ k) (hδ₁ k)
  exact ⟨
    { data := data
      ambient := g.ambient
      ambient_open := g.ambient_open
      ambient_locallyFinite := g.ambient_locallyFinite
      carrier_to_ambient := g.carrier_to_ambient
      weight := g.weight
      subordinate := g.subordinate
      compact_tsupport := collarControlledCover_compact_tsupport g
      tube := fun k a ha t ↦ by
        change (g.data k).map
          (a, collarScaleIco (δ k) (hδ₀ k) (hδ₁ k) t) ∈ g.ambient k
        exact htube k a ha t }⟩

theorem collarFiniteMapOn_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) (m : ℕ) (W : Set A)
    (hm : ∀ a ∈ W, collarPartialWeight g m a = 1) :
    collarFiniteMapOn hA g m W =
      (collarStageHomeomorph hA g m).symm ∘ collarStageStrip g m W hm := by
  funext z
  apply (collarStageHomeomorph hA g m).injective
  simp only [Function.comp_apply]
  rw [(collarStageHomeomorph hA g m).apply_symm_apply]
  apply Subtype.ext
  rw [collarStageHomeomorph_apply_val]
  exact collarFiniteMap_recover hA g m (z.1.val, z.2) (hm z.1.val z.1.property)

theorem collarFiniteMapOn_isOpenEmbedding
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) (m : ℕ) (W : Set A) (hW : IsOpen W)
    (hm : ∀ a ∈ W, collarPartialWeight g m a = 1) :
    Topology.IsOpenEmbedding (collarFiniteMapOn hA g m W) := by
  rw [collarFiniteMapOn_eq hA g m W hm]
  exact (collarStageHomeomorph hA g m).symm.isOpenEmbedding.comp
    (collarStageStrip_isOpenEmbedding g m W hW hm)

theorem collarGluedMap_isOpenMap
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) : IsOpenMap (collarGluedMap hA g) := by
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzS, rfl⟩
  obtain ⟨m, hm⟩ := collarPartialWeight_eventually_eq_one g z.1
  obtain ⟨W, hWsub, hWopen, hzW⟩ := mem_nhds_iff.mp hm
  have hmW : ∀ a ∈ W, collarPartialWeight g m a = 1 := fun a ha ↦ hWsub ha
  let inc : W × Set.Ico (0 : ℝ) 1 → A × Set.Ico (0 : ℝ) 1 :=
    fun w ↦ (w.1.val, w.2)
  have hinc : Topology.IsOpenEmbedding inc :=
    hWopen.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id
  let T : Set (W × Set.Ico (0 : ℝ) 1) := inc ⁻¹' S
  have hT : IsOpen T := hS.preimage hinc.continuous
  have hopen : IsOpen (collarFiniteMapOn hA g m W '' T) :=
    (collarFiniteMapOn_isOpenEmbedding hA g m W hWopen hmW).isOpenMap T hT
  let w : W × Set.Ico (0 : ℝ) 1 := (⟨z.1, hzW⟩, z.2)
  have hwT : w ∈ T := hzS
  have hcontains : collarGluedMap hA g z ∈ collarFiniteMapOn hA g m W '' T := by
    refine ⟨w, hwT, ?_⟩
    exact (collarGluedMap_eq_finite hA g m z (hmW z.1 hzW)).symm
  apply mem_of_superset (hopen.mem_nhds hcontains)
  rintro y ⟨q, hqT, rfl⟩
  let v : A × Set.Ico (0 : ℝ) 1 := inc q
  have hvS : v ∈ S := hqT
  refine ⟨v, hvS, ?_⟩
  exact collarGluedMap_eq_finite hA g m v (hmW q.1.val q.1.property)

theorem collarGluedMap_isOpenEmbedding
    {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (g : collarPreparedCover X A) : Topology.IsOpenEmbedding (collarGluedMap hA g) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (collarGluedMap_continuous hA g) (collarGluedMap_injective hA g)
    (collarGluedMap_isOpenMap hA g)

theorem collarAbstractGluing
    {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {A : Set X} [Nonempty A] [LindelofSpace A] [LocallyCompactSpace A]
    [RegularSpace A] [NormalSpace A] [ParacompactSpace A]
    (hA : IsClosed A)
    (hlocal : ∀ a : A, ∃ d : collarLocalData X A, a ∈ d.carrier) :
    ∃ c : A × Set.Ico (0 : ℝ) 1 → X,
      Topology.IsOpenEmbedding c ∧
        ∀ a : A, c (a, ⟨(0 : ℝ), by simp⟩) = a.val := by
  obtain ⟨g⟩ := collarExistsGluingCover hlocal
  obtain ⟨g'⟩ := collarExistsControlledCover hA g
  obtain ⟨g''⟩ := collarPrepareCover g'
  exact ⟨collarGluedMap hA g'', collarGluedMap_isOpenEmbedding hA g'',
    collarGluedMap_zero hA g''⟩

/--
For `n ≥ 1` and a Hausdorff second-countable `C^∞` manifold with boundary `M` modeled on
`EuclideanHalfSpace n` via `𝓡∂ n`, there exists an open embedding collar `c : boundary M × [0, 1)
→ M` with `c (b, 0)=b`. Source: M. Hirsch, Differential Topology, GTM 33; J. Lee, Introduction to
Smooth Manifolds, 2nd ed.; Kosinski, Differential Manifolds; Lean states topological collar
`IsOpenEmbedding` corollary for `EuclideanHalfSpace` model.

Proves `Wanted` entry `topological_collar_neighborhood_of_smooth_manifold_with_boundary`.

Proof: Local chart collars are glued by Brown's external-collar construction, following Hatcher,
*Algebraic Topology*, Proposition 3.42, and the locally finite extension of Connelly (1971).
-/
theorem topological_collar_neighborhood_of_smooth_manifold_with_boundary
    {n : ℕ} [NeZero n]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) (⊤ : ℕ∞) M] [T2Space M] [SecondCountableTopology M] :
    ∃ (c : (↥(ModelWithCorners.boundary (I := 𝓡∂ n) M) × ↥(Set.Ico (0 : ℝ) 1)) → M),
      Topology.IsOpenEmbedding c ∧
        ∀ (b : ↥(ModelWithCorners.boundary (I := 𝓡∂ n) M)),
          c (b, ⟨(0 : ℝ), by simp [Set.mem_Ico]⟩) = b.val := by
  classical
  let A : Set M := ModelWithCorners.boundary (I := 𝓡∂ n) M
  change ∃ c : A × Set.Ico (0 : ℝ) 1 → M,
    Topology.IsOpenEmbedding c ∧ ∀ b : A, c (b, ⟨(0 : ℝ), by simp⟩) = b.val
  have hA : IsClosed A := collarBoundary_isClosed (n := n) (M := M)
  rcases isEmpty_or_nonempty A with hEmpty | hNonempty
  · let _ : IsEmpty A := hEmpty
    let c : A × Set.Ico (0 : ℝ) 1 → M := fun z ↦ isEmptyElim z.1
    refine ⟨c, ?_, fun b ↦ isEmptyElim b⟩
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_of_discreteTopology
    · intro z
      exact isEmptyElim z.1
    · intro S _
      have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z _ ↦ isEmptyElim z.1
      rw [hS, image_empty]
      exact isOpen_empty
  · let _ : Nonempty A := hNonempty
    let _ : LocallyCompactSpace M :=
      Manifold.locallyCompact_of_finiteDimensional (𝓡∂ n)
    let _ : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
    let _ : ParacompactSpace M := collarParacompactSpace (n := n) (M := M)
    let _ : LocallyCompactSpace A := hA.locallyCompactSpace
    let _ : ParacompactSpace A :=
      collarBoundaryParacompactSpace (n := n) (M := M)
    exact collarAbstractGluing hA (collarExistsLocalData (n := n) (M := M))

end MathlibExt.Geometry.Manifold.CollarNeighborhoodWanted
end
