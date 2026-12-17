module
public import Def.Geometry.Manifold.LocalParametrization
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped Topology Manifold ContDiff
open Manifold MathlibExt.Geometry.Manifold.LocalParametrizationWanted


/--
[levelParam_isImmersion_equiv_graph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma levelParam_isImmersion_equiv_graph_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞ω}
-- given
  (h : E → F) (h₀ : ContDiff ℝ n h) (e : (E × F) ≃L[ℝ] G) :
-- imply
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, G) n (fun x => e (x, h x)) := by
-- proof
  let q := levelParam_graphDiffeomorph h h₀ e
  have hq : q.toHomeomorph.toOpenPartialHomeomorph ∈
    IsManifold.maximalAtlas 𝓘(ℝ, G) n G := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · simpa using q.contMDiff.contMDiffOn
    · simpa using q.symm.contMDiff.contMDiffOn
  apply (show IsImmersionOfComplement F 𝓘(ℝ, E) 𝓘(ℝ, G) n
    (fun x => e (x, h x)) from ?_).isImmersion
  intro x
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (e.contDiff.comp (contDiff_id.prodMk h₀)).continuous.continuousAt
    e (chartAt E x) q.toHomeomorph.toOpenPartialHomeomorph
    (mem_chart_source E x) (by simp)
    (IsManifold.chart_mem_maximalAtlas x) hq
  intro y hy
  change e ((e.symm (e (y, h y))).1,
    (e.symm (e (y, h y))).2 - h (e.symm (e (y, h y))).1) = e (y, 0)
  simp

/--
[isImmersion_graph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma contDiff_isImmersion_graph_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞ω} {h : E → F}
-- given
  (h₀ : ContDiff ℝ n h) :
-- imply
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E × F) n (fun x => (x, h x)) := by
-- proof
  simpa using levelParam_isImmersion_equiv_graph_aux h h₀
    (ContinuousLinearEquiv.refl ℝ (E × F))

/--
[levelParam_exists_contDiff_extension](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma levelParam_exists_contDiff_extension_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E} {g : E → F}
-- given
  (h_s : s ∈ 𝓝 x) (h_g : ContDiffOn ℝ 1 g s) :
-- imply
  ∃ U : Set E, IsOpen U ∧ U ∈ 𝓝 x ∧ U ⊆ s ∧
    ∃ h : E → F, ContDiff ℝ 1 h ∧ U.EqOn h g := by
-- proof
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h_s
  let χ : ContDiffBump x := {
    rIn := r / 3
    rOut := 2 * r / 3
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  let h (y : E) : F := χ y • g y
  have hh_ball : ContDiffOn ℝ 1 h (Metric.ball x r) := by
    exact χ.contDiff.contDiffOn.smul (h_g.mono hball)
  have hh_out : ContDiffOn ℝ 1 h ((Metric.closedBall x χ.rOut)ᶜ) := by
    have hz : ContDiffOn ℝ 1 (fun _ : E => (0 : F))
      ((Metric.closedBall x χ.rOut)ᶜ) := contDiffOn_const
    apply hz.congr
    intro y hy
    have hdist : χ.rOut ≤ dist y x := by
      simp only [Set.mem_compl_iff, Metric.mem_closedBall] at hy
      exact le_of_not_ge hy
    simp [h, χ.zero_of_le_dist hdist]
  have hcover : Metric.ball x r ∪ (Metric.closedBall x χ.rOut)ᶜ = Set.univ := by
    have hout : χ.rOut < r := by
      dsimp [χ]
      linarith
    have hclosed : Metric.closedBall x χ.rOut ⊆ Metric.ball x r :=
      Metric.closedBall_subset_ball hout
    ext y
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    if hy : y ∈ Metric.closedBall x χ.rOut then
      exact Or.inl (hclosed hy)
    else
      exact Or.inr hy
  have hh : ContDiff ℝ 1 h := contDiff_of_contDiffOn_union_of_isOpen
    hh_ball hh_out hcover Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
  refine ⟨Metric.ball x χ.rIn, Metric.isOpen_ball, Metric.ball_mem_nhds x χ.rIn_pos,
    (Metric.ball_subset_ball ?_).trans hball, h, hh, ?_⟩
  ·
    dsimp [χ]
    linarith
  intro y hy
  have hy' : y ∈ Metric.closedBall x χ.rIn := Metric.ball_subset_closedBall hy
  simp [h, χ.one_of_mem_closedBall hy']

/--
[levelParam_image_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma levelParam_image_eq_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g h : G → F} {U₀ U : Set G} {V S : Set E}
-- given
  (e : E ≃L[ℝ] G × F)
  (h_u : U ⊆ U₀) (h_eq : U.EqOn h g)
  (h_graph : V ∩ S = V ∩ e ⁻¹' {p : G × F | p.1 ∈ U₀ ∧ p.2 = g p.1}) :
-- imply
  (fun u => e.symm (u, h u)) ''
    (U ∩ (fun u => e.symm (u, h u)) ⁻¹'
      (V ∩ e ⁻¹' {p : G × F | p.1 ∈ U})) =
    (V ∩ e ⁻¹' {p : G × F | p.1 ∈ U}) ∩ S := by
-- proof
  ext x
  constructor
  ·
    rintro ⟨u, ⟨hu, huV⟩, rfl⟩
    refine ⟨huV, ?_⟩
    refine (h_graph.symm ▸ (show e.symm (u, h u) ∈
      V ∩ e ⁻¹' {p : G × F | p.1 ∈ U₀ ∧ p.2 = g p.1} from ?_)).2
    refine ⟨huV.1, ?_⟩
    simpa using ⟨h_u hu, h_eq hu⟩
  ·
    rintro ⟨hxW, hxS⟩
    have hxgraph : x ∈ V ∩ e ⁻¹' {p : G × F |
      p.1 ∈ U₀ ∧ p.2 = g p.1} := by
      rw [← h_graph]
      exact ⟨hxW.1, hxS⟩
    let u := (e x).1
    have hu : u ∈ U := hxW.2
    have hφx : e.symm (u, h u) = x := by
      apply e.injective
      rw [e.apply_symm_apply]
      apply Prod.ext
      · rfl
      · exact (h_eq hu).trans hxgraph.2.2.symm
    refine ⟨u, ⟨hu, ?_⟩, hφx⟩
    change e.symm (u, h u) ∈ V ∩ e ⁻¹' {p : G × F | p.1 ∈ U}
    rwa [hφx]

/--
[regularLevelSet_localParametrization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma main
  {k m : ℕ}
  {f : EuclideanSpace ℝ (Fin (k + m)) → EuclideanSpace ℝ (Fin m)}
  {x₀ : EuclideanSpace ℝ (Fin (k + m))}
-- given
  (h_f : ContDiff ℝ 1 f)
  (h_reg : Function.Surjective (fderiv ℝ f x₀)) :
-- imply
  ∃ U : Set (EuclideanSpace ℝ (Fin k)), ∃ _ : IsOpen U,
    ∃ u₀ : EuclideanSpace ℝ (Fin k), ∃ _ : u₀ ∈ U,
    ∃ φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + m)),
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ ∧
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ ∧
    ∃ V, V ∈ 𝓝 x₀ ∧ φ '' (U ∩ φ ⁻¹' V) = V ∩ f ⁻¹' {f x₀} ∧ φ u₀ = x₀ := by
-- proof
  obtain ⟨e, U₀, hU₀, g, hg, V₀, hV₀, hgraph⟩ :=
    ContDiff.exists_localGraph_of_surjective_fderiv
      (E := EuclideanSpace ℝ (Fin (k + m)))
      (G := EuclideanSpace ℝ (Fin k))
      (F := EuclideanSpace ℝ (Fin m))
      (by simp only [finrank_euclideanSpace_fin]) f h_f x₀ h_reg
  obtain ⟨U, hUopen, hUnhds, hUsub, h, hh, hhg⟩ :=
    levelParam_exists_contDiff_extension_aux hU₀ hg
  let u₀ := (e x₀).1
  let φ := fun u => e.symm (u, h u)
  let V := V₀ ∩ e ⁻¹'
    {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) | p.1 ∈ U}
  have hu₀ : u₀ ∈ U := by
    exact mem_of_mem_nhds hUnhds
  have hV : V ∈ 𝓝 x₀ := by
    apply Filter.inter_mem hV₀
    change (fun x => (e x).1) ⁻¹' U ∈ 𝓝 x₀
    exact (continuous_fst.comp e.continuous).continuousAt.preimage_mem_nhds hUnhds
  have hx₀graph : x₀ ∈ V₀ ∩ e ⁻¹'
    {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ U₀ ∧ p.2 = g p.1} := by
    rw [← hgraph]
    exact ⟨mem_of_mem_nhds hV₀, by simp⟩
  have hφu₀ : φ u₀ = x₀ := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · exact (hhg hu₀).trans hx₀graph.2.2.symm
  have hφdiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ := by
    apply contMDiff_iff_contDiff.mpr
    exact e.symm.contDiff.comp (contDiff_id.prodMk hh)
  have hφimm : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ := by
    exact levelParam_isImmersion_equiv_graph_aux h hh e.symm
  refine ⟨U, hUopen, u₀, hu₀, φ, hφdiff, hφimm, V, hV, ?_, hφu₀⟩
  simpa [φ, V] using levelParam_image_eq_aux e hUsub hhg hgraph

/--
[_root_.ContDiff.isImmersion_graph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/LocalParametrization.lean)
-/
@[path]
private lemma contDiff_isImmersion_graph_eq_aux
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞ω}
  {h : E → F}
-- given
  (h₀ : ContDiff ℝ n h) :
-- imply
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E × F) n (fun x => (x, h x)) :=
-- proof
  contDiff_isImmersion_graph_aux h₀


public abbrev MathlibExt.Geometry.Manifold.LocalParametrizationWanted.levelParam_isImmersion_equiv_graph
  {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞ω} (h : E → F) (hh : ContDiff ℝ n h) (e : (E × F) ≃L[ℝ] G) :
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, G) n (fun x => e (x, h x)) :=
  levelParam_isImmersion_equiv_graph_aux h hh e

public abbrev _root_.ContDiff.isImmersion_graph
  {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞ω} {h : E → F} (hh : ContDiff ℝ n h) :
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E × F) n (fun x => (x, h x)) :=
  contDiff_isImmersion_graph_aux hh

public abbrev MathlibExt.Geometry.Manifold.LocalParametrizationWanted.levelParam_exists_contDiff_extension
  {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {x : E} {g : E → F}
  (hs : s ∈ 𝓝 x) (hg : ContDiffOn ℝ 1 g s) :
  ∃ U : Set E, IsOpen U ∧ U ∈ 𝓝 x ∧ U ⊆ s ∧
    ∃ h : E → F, ContDiff ℝ 1 h ∧ U.EqOn h g :=
  levelParam_exists_contDiff_extension_aux hs hg

public abbrev MathlibExt.Geometry.Manifold.LocalParametrizationWanted.levelParam_image_eq
  {E G F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (e : E ≃L[ℝ] G × F) {g h : G → F} {U₀ U : Set G} {V S : Set E}
  (hU : U ⊆ U₀) (heq : U.EqOn h g)
  (hgraph : V ∩ S = V ∩ e ⁻¹' {p : G × F | p.1 ∈ U₀ ∧ p.2 = g p.1}) :
  (fun u => e.symm (u, h u)) ''
    (U ∩ (fun u => e.symm (u, h u)) ⁻¹'
      (V ∩ e ⁻¹' {p : G × F | p.1 ∈ U})) =
    (V ∩ e ⁻¹' {p : G × F | p.1 ∈ U}) ∩ S :=
  levelParam_image_eq_aux e hU heq hgraph

public abbrev MathlibExt.Geometry.Manifold.LocalParametrizationWanted.regularLevelSet_localParametrization
  {k m : ℕ}
  {f : EuclideanSpace ℝ (Fin (k + m)) → EuclideanSpace ℝ (Fin m)}
  {x₀ : EuclideanSpace ℝ (Fin (k + m))}
  (hf : ContDiff ℝ 1 f)
  (hreg : Function.Surjective (fderiv ℝ f x₀)) :
  ∃ U : Set (EuclideanSpace ℝ (Fin k)), ∃ _ : IsOpen U,
    ∃ u₀ : EuclideanSpace ℝ (Fin k), ∃ _ : u₀ ∈ U,
    ∃ φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + m)),
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ ∧
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + m))) 1 φ ∧
    ∃ V, V ∈ 𝓝 x₀ ∧ φ '' (U ∩ φ ⁻¹' V) = V ∩ f ⁻¹' {f x₀} ∧ φ u₀ = x₀ :=
  main (f := f) (x₀ := x₀) hf hreg

public abbrev ContDiff_isImmersion_graph_eq
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞ω}
  {h : E → F}
  (hh : ContDiff ℝ n h) :
  IsImmersion 𝓘(ℝ, E) 𝓘(ℝ, E × F) n (fun x => (x, h x)) :=
  contDiff_isImmersion_graph_eq_aux hh


-- created on 2026-10-20
-- updated on 2026-12-17
