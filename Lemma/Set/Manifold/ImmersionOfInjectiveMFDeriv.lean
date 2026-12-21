module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Geometry.Manifold.ImmersionOfInjectiveMFDeriv
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open scoped Topology ContDiff
open Function Set Manifold MathlibExt.Geometry.Manifold.ImmersionOfInjectiveMFDerivWanted


/--
[immersionInj_iftHomeomorph](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma main
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {g : E → F} {U : Set E} {a : E} {g' : E ≃L[𝕜] F}
-- given
  (h_n : n ≥ 1) (h_U : IsOpen U) (h_a : a ∈ U) (h_g : ContDiffOn 𝕜 n g U)
  (h_deriv : HasFDerivAt g (g' : E →L[𝕜] F) a) :
-- imply
  ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ h.source ⊆ U ∧
    ⇑h = g ∧ ContDiffOn 𝕜 n h h.source ∧ ContDiffOn 𝕜 n h.symm h.target := by
-- proof
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h_n)
  have hga : ContDiffAt 𝕜 n g a := h_g.contDiffAt (h_U.mem_nhds h_a)
  have hcont : ContinuousOn (fderiv 𝕜 g) U :=
    h_g.continuousOn_fderiv_of_isOpen h_U h_n
  set W : Set E := U ∩ fderiv 𝕜 g ⁻¹'
    Set.range ContinuousLinearEquiv.toContinuousLinearMap with hWdef
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact hcont.isOpen_inter_preimage h_U ContinuousLinearEquiv.isOpen
  have haW : a ∈ W := by
    refine ⟨h_a, g', ?_⟩
    exact h_deriv.fderiv.symm
  set h0 := hga.toOpenPartialHomeomorph g h_deriv hn0 with hh0def
  have h0coe : ⇑h0 = g := hga.toOpenPartialHomeomorph_coe h_deriv hn0
  have hamem : a ∈ h0.source :=
    hga.mem_toOpenPartialHomeomorph_source h_deriv hn0
  set h := h0.restrOpen W hWopen with hhdef
  have hcoe : ⇑h = g := by
    rwa [hhdef, OpenPartialHomeomorph.coe_restrOpen]
  have hsource : h.source = h0.source ∩ W := by
    rw [hhdef]
    exact OpenPartialHomeomorph.restrOpen_source h0 W hWopen
  refine ⟨h, ?_, ?_, hcoe, ?_, ?_⟩
  ·
    rw [hsource]
    exact ⟨hamem, haW⟩
  ·
    intro z hz
    rw [hsource, hWdef, Set.mem_inter_iff, Set.mem_inter_iff] at hz
    simpa using hz.2.1
  ·
    rw [hcoe]
    exact h_g.mono fun z hz => by
      rw [hsource, hWdef, Set.mem_inter_iff, Set.mem_inter_iff] at hz
      simpa using hz.2.1
  ·
    intro y hy
    have hxy : h.symm y ∈ h0.source ∩ W := by
      have hbase : h.symm y ∈ h.source := h.map_target hy
      rwa [hsource] at hbase
    obtain ⟨-, hxU, hxrange⟩ := hWdef ▸ hxy
    obtain ⟨e, he⟩ := hxrange
    have hAt : ContDiffAt 𝕜 n g (h.symm y) := h_g.contDiffAt (h_U.mem_nhds hxU)
    have hHas : HasFDerivAt g (e : E →L[𝕜] F) (h.symm y) := by
      have hbase := (hAt.differentiableAt hn0).hasFDerivAt
      rwa [← he] at hbase
    exact (h.contDiffAt_symm hy (by rwa [hcoe]) (by rwa [hcoe])).contDiffWithinAt

/--
[immersionInj_contDiffOn_writtenInExtChartAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma immersionInj_contDiffOn_writtenInExtChartAt_path
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {x : M}
-- given
  (h_fn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) :
-- imply
  ∃ U : Set E, IsOpen U ∧ extChartAt I x x ∈ U ∧
    ContDiffOn 𝕜 n (writtenInExtChartAt I J x f) U := by
-- proof
  obtain ⟨s, hs, hsopen, hxs⟩ := eventually_nhds_iff.mp h_fn
  have hcont : ContinuousOn f s := fun y hy =>
    (hs y hy).continuousAt.continuousWithinAt
  set W : Set M :=
    (s ∩ f ⁻¹' (chartAt G (f x)).source) ∩ (chartAt H x).source with hWdef
  have hWopen : IsOpen W := by
    rw [hWdef]
    exact (hcont.isOpen_inter_preimage hsopen (chartAt G (f x)).open_source).inter
      (chartAt H x).open_source
  have hxW : x ∈ W := by
    rw [hWdef]
    exact ⟨⟨hxs, mem_chart_source G (f x)⟩, mem_chart_source H x⟩
  have hWsource : W ⊆ (extChartAt I x).source := by
    intro y hy
    rw [extChartAt_source]
    exact (hWdef ▸ hy).2
  have hWmaps : MapsTo f W (extChartAt J (f x)).source := by
    intro y hy
    rw [extChartAt_source]
    exact (hWdef ▸ hy).1.2
  have hWdiff : ContMDiffOn I J n f W := fun y hy =>
    (hs y (hWdef ▸ hy).1.1).contMDiffWithinAt
  have hcoord : ContDiffOn 𝕜 n (writtenInExtChartAt I J x f) (extChartAt I x '' W) :=
    (contMDiffOn_iff_of_subset_source' hWsource hWmaps).mp hWdiff
  set domExt : OpenPartialHomeomorph M E :=
    (chartAt H x).transHomeomorph I.toHomeomorph with hdomExtdef
  have hdomExtCoe : ⇑domExt = extChartAt I x := rfl
  refine ⟨extChartAt I x '' W, ?_, ⟨x, hxW, rfl⟩, hcoord⟩
  rw [← hdomExtCoe]
  apply domExt.isOpen_image_of_subset_source hWopen
  simpa [domExt, hdomExtdef] using hWsource

/--
[immersionInj_complementEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma immersionInj_complementEquiv_path
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  {L : E →L[𝕜] E'}
-- given
  (h_inj : Function.Injective L)
  (h_compl : L.range.ClosedComplemented) :
-- imply
  ∃ e : (E × h_compl.complement) ≃L[𝕜] E',
    ∀ z, e z = L z.1 + z.2 := by
-- proof
  let eRange : E ≃L[𝕜] L.range := L.equivRange h_inj h_compl.isClosed
  let eProd : (E × h_compl.complement) ≃L[𝕜] (L.range × h_compl.complement) :=
    ContinuousLinearEquiv.prodCongr eRange (ContinuousLinearEquiv.refl 𝕜 h_compl.complement)
  let e : (E × h_compl.complement) ≃L[𝕜] E' :=
    eProd.trans <| L.range.prodEquivOfIsTopCompl h_compl.complement
      h_compl.isTopCompl_complement
  refine ⟨e, fun z => ?_⟩
  simp [e, eProd, eRange, Submodule.prodEquivOfIsTopCompl_apply]
  rfl

/--
[immersionInj_codChart](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma immersionInj_codChart_path
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold J n N]
  {q : OpenPartialHomeomorph F E'} {y : N}
-- given
  (e : F ≃L[𝕜] E')
  (h_q : ContDiffOn 𝕜 n q q.source)
  (h_qsymm : ContDiffOn 𝕜 n q.symm q.target)
  (h_yq : extChartAt J y y ∈ q.target) :
-- imply
  ∃ c : OpenPartialHomeomorph N G, y ∈ c.source ∧
    c ∈ IsManifold.maximalAtlas J n N ∧
    ⇑(c.extend J) = e ∘ q.symm ∘ extChartAt J y := by
-- proof
  let c0 : OpenPartialHomeomorph N E' :=
    (chartAt G y).transHomeomorph J.toHomeomorph
  let r : OpenPartialHomeomorph E' E' :=
    q.symm.transHomeomorph e.toHomeomorph
  let cE : OpenPartialHomeomorph N E' := c0.trans r
  let c : OpenPartialHomeomorph N G := cE.transHomeomorph J.toHomeomorph.symm
  have hc0 : ContMDiffOn J 𝓘(𝕜, E') n c0 c0.source := by
    have hfun : (c0 : N → E') = (chartAt G y).extend J := by
      funext z
      rfl
    have hsource : c0.source = (chartAt G y).source := rfl
    rw [hfun, hsource]
    exact (chartAt G y).contMDiffOn_extend (IsManifold.chart_mem_maximalAtlas y)
  have hc0symm : ContMDiffOn 𝓘(𝕜, E') J n c0.symm c0.target := by
    have hfun : (c0.symm : E' → N) = ((chartAt G y).extend J).symm := by
      funext z
      rfl
    have htarget : c0.target = J '' (chartAt G y).target := by
      change J.symm ⁻¹' (chartAt G y).target = J '' (chartAt G y).target
      rw [J.image_eq, J.range_eq_univ, inter_univ]
    rw [hfun, htarget]
    exact contMDiffOn_extend_symm (IsManifold.chart_mem_maximalAtlas (I := J) y)
  have hr : ContDiffOn 𝕜 n r r.source := by
    have h := e.contDiff.contDiffOn.comp h_qsymm (mapsTo_univ _ _)
    simpa [r] using h
  have hrsymm : ContDiffOn 𝕜 n r.symm r.target := by
    have htarget : r.target = e.symm ⁻¹' q.source := by
      ext z
      simp [r]
    rw [htarget]
    change ContDiffOn 𝕜 n (q ∘ e.symm) (fun z => e.symm z ∈ q.source)
    exact h_q.comp e.symm.contDiff.contDiffOn (fun _ hz => hz)
  have hcE : ContMDiffOn J 𝓘(𝕜, E') n cE cE.source := by
    have hsource : cE.source ⊆ c0.source := by
      intro z hz
      change z ∈ (c0.trans r).source at hz
      rw [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff] at hz
      simpa using hz.1
    have hmaps : MapsTo c0 cE.source r.source := by
      intro z hz
      change z ∈ (c0.trans r).source at hz
      rw [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff] at hz
      simpa using hz.2
    have h := hr.contMDiffOn.comp (hc0.mono hsource) hmaps
    simpa [cE] using h
  have hcEsymm : ContMDiffOn 𝓘(𝕜, E') J n cE.symm cE.target := by
    have htarget : cE.target ⊆ r.target := by
      intro z hz
      change z ∈ (c0.trans r).target at hz
      rw [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff] at hz
      simpa using hz.1
    have hmaps : MapsTo r.symm cE.target c0.target := by
      intro z hz
      change z ∈ (c0.trans r).target at hz
      rw [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff] at hz
      simpa using hz.2
    have h := hc0symm.comp (hrsymm.contMDiffOn.mono htarget) hmaps
    simpa [cE] using h
  have hc : ContMDiffOn J J n c c.source := by
    change ContMDiffOn J J n (J.symm ∘ cE) cE.source
    exact J.contMDiffOn_symm.comp hcE fun _ _ => by
      rw [J.range_eq_univ]
      exact mem_univ _
  have hcsymm : ContMDiffOn J J n c.symm c.target := by
    change ContMDiffOn J J n (cE.symm ∘ J) (J ⁻¹' cE.target)
    exact hcEsymm.comp J.contMDiff.contMDiffOn fun _ hz => hz
  refine ⟨c, ?_, c.mem_maximalAtlas_of_contMDiffOn hc hcsymm, ?_⟩
  ·
    change y ∈ (c0.trans r).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    ·
      change y ∈ (chartAt G y).source
      exact mem_chart_source G y
    ·
      change extChartAt J y y ∈ q.target
      exact h_yq
  ·
    funext z
    simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
    change J (J.symm (e (q.symm (extChartAt J y z)))) = _
    rw [J.right_inv]
    simp [J.range_eq_univ]

/--
[Manifold.IsImmersionAt.of_injective_mfderiv_of_closedComplemented_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma manifold_isImmersionAt_of_injective_mfderiv_of_closedComplemented_range_path
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E'] [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N}
  {x : M}
-- given
  (h_n : n ≥ 1)
  (h_fn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
  (h_deriv : Function.Injective (mfderiv I J f x : E →L[𝕜] E'))
  (h_compl : (mfderiv I J f x : E →L[𝕜] E').range.ClosedComplemented) :
-- imply
  IsImmersionAt I J n f x := by
-- proof
  let L : E →L[𝕜] E' := (mfderiv I J f x : E →L[𝕜] E')
  change L.range.ClosedComplemented at h_compl
  let : CompleteSpace h_compl.complement := h_compl.isClosed_complement.completeSpace_coe
  obtain ⟨e, he⟩ := immersionInj_complementEquiv_path (L := L) (h_inj := h_deriv) (h_compl := h_compl)
  obtain ⟨U, hUopen, hxU, hgU⟩ :=
    immersionInj_contDiffOn_writtenInExtChartAt_path (h_fn := h_fn)
  let g : E → E' := writtenInExtChartAt I J x f
  let x0 : E := extChartAt I x x
  have hfx : ContMDiffAt I J n f x := h_fn.self_of_nhds
  have hn0 : n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one h_n)
  have hmd : MDifferentiableAt I J f x := hfx.mdifferentiableAt hn0
  have hfg : HasFDerivAt g L x0 := by
    have hdiff : DifferentiableAt 𝕜 g x0 := by
      simpa [g, x0, I.range_eq_univ, differentiableWithinAt_univ] using
        hmd.differentiableWithinAt_writtenInExtChartAt
    have hbase := hdiff.hasFDerivAt
    have hLeq : fderiv 𝕜 g x0 = L := by
      have h := hmd.mfderiv_abuse
      change L = fderivWithin 𝕜 g (Set.range I) x0 at h
      simpa [I.range_eq_univ] using h.symm
    rwa [hLeq] at hbase
  let incl : (E × h_compl.complement) →L[𝕜] E' :=
    h_compl.complement.subtypeL.comp
      (ContinuousLinearMap.snd 𝕜 E h_compl.complement)
  let Ψ (z : E × h_compl.complement) : E' := g z.1 + (z.2 : E')
  have hΨsmooth : ContDiffOn 𝕜 n Ψ (U ×ˢ (Set.univ : Set h_compl.complement)) := by
    have hfirst : ContDiffOn 𝕜 n (g ∘ Prod.fst)
      (U ×ˢ (Set.univ : Set h_compl.complement)) :=
      hgU.comp contDiffOn_fst fun _ hz => hz.1
    have hsecond : ContDiffOn 𝕜 n incl
      (U ×ˢ (Set.univ : Set h_compl.complement)) :=
      incl.contDiff.contDiffOn
    simpa [Ψ, incl, Function.comp_def] using hfirst.add hsecond
  have hΨderiv : HasFDerivAt Ψ
    (e : (E × h_compl.complement) →L[𝕜] E') (x0, 0) := by
    have hfst : HasFDerivAt (Prod.fst : E × h_compl.complement → E)
      (ContinuousLinearMap.fst 𝕜 E h_compl.complement)
      (x0, (0 : h_compl.complement)) := hasFDerivAt_fst
    have hfirst := hfg.comp (x0, (0 : h_compl.complement)) hfst
    have hsecond : HasFDerivAt incl incl (x0, (0 : h_compl.complement)) :=
      incl.hasFDerivAt
    have hsum := hfirst.add hsecond
    have hmap : L.comp (ContinuousLinearMap.fst 𝕜 E h_compl.complement) + incl =
      (e : (E × h_compl.complement) →L[𝕜] E') := by
      apply ContinuousLinearMap.ext
      intro z
      change L z.1 + (z.2 : E') = e z
      rw [he]
    rw [hmap] at hsum
    convert hsum using 1
    ext z
    simp [Ψ, incl, Function.comp_def]
  obtain ⟨q, hxq, hqsource, hqcoe, hqsmooth, hqsymmsmooth⟩ :=
    main (g := Ψ)
      (U := U ×ˢ (Set.univ : Set h_compl.complement))
      (a := (x0, (0 : h_compl.complement))) (g' := e) h_n
      (hUopen.prod isOpen_univ)
      ⟨hxU, mem_univ (0 : h_compl.complement)⟩ hΨsmooth hΨderiv
  have hyq : extChartAt J (f x) (f x) ∈ q.target := by
    have h := q.map_source hxq
    rw [congrFun hqcoe (x0, 0)] at h
    simpa [Ψ, g, x0, writtenInExtChartAt, extChartAt_to_inv] using h
  obtain ⟨codChart, hfxcod, hcodAtlas, hcodEq⟩ :=
    immersionInj_codChart_path (q := q) (e := e) (h_q := hqsmooth) (h_qsymm := hqsymmsmooth) (y := f x) (h_yq := hyq)
  set V : Set E := (fun u => (u, (0 : h_compl.complement))) ⁻¹' q.source with hVdef
  have hVopen : IsOpen V := q.open_source.preimage (continuous_id.prodMk continuous_const)
  have hxV : x0 ∈ V := hxq
  set s : Set M := (extChartAt I x).source ∩ extChartAt I x ⁻¹' V with hsdef
  have hsopen : IsOpen s := by
    rw [hsdef]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) hVopen
  have hxs : x ∈ s := by
    rw [hsdef]
    exact ⟨mem_extChartAt_source x, hxV⟩
  let domChart : OpenPartialHomeomorph M H := (chartAt H x).restr s
  let hxdom : x ∈ domChart.source := by
    change x ∈ ((chartAt H x).restr s).source
    rw [OpenPartialHomeomorph.restr_source' (chartAt H x) s hsopen]
    exact ⟨mem_chart_source H x, hxs⟩
  apply IsImmersionAt.mk_of_continuousAt hfx.continuousAt e domChart codChart
    hxdom hfxcod
    (restr_mem_maximalAtlas (contDiffGroupoid n I) (IsManifold.chart_mem_maximalAtlas x) hsopen)
    hcodAtlas
  intro u hu
  have hydom : (domChart.extend I).symm u ∈ domChart.source := by
    have h := (domChart.extend I).map_target hu
    rwa [OpenPartialHomeomorph.extend_source] at h
  have hys : (domChart.extend I).symm u ∈ s := by
    change (domChart.extend I).symm u ∈ ((chartAt H x).restr s).source at hydom
    rw [OpenPartialHomeomorph.restr_source' (chartAt H x) s hsopen, Set.mem_inter_iff] at hydom
    simpa using hydom.2
  have hueq : extChartAt I x ((domChart.extend I).symm u) = u :=
    (domChart.extend I).right_inv hu
  have huq : (u, (0 : h_compl.complement)) ∈ q.source := by
    have := (hsdef ▸ hys).2
    rw [hVdef] at this
    change (extChartAt I x ((domChart.extend I).symm u), 0) ∈ q.source at this
    rwa [hueq] at this
  change codChart.extend J (f ((domChart.extend I).symm u)) = e (u, 0)
  rw [congrFun hcodEq (f ((domChart.extend I).symm u))]
  change e (q.symm (g u)) = e (u, 0)
  have hqu : q (u, (0 : h_compl.complement)) = g u := by
    rw [congrFun hqcoe (u, 0)]
    simp [Ψ]
  rw [← hqu, q.left_inv huq]
/--
[immersionAt_of_injective_mfderiv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
@[path]
private lemma immersionAt_of_injective_mfderiv_path
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  [TopologicalSpace H] [TopologicalSpace G]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E'' G} [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N}
  {x : M}
-- given
  (h_n : n ≥ 1)
  (h_fn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
  (h_deriv : Function.Injective (mfderiv I J f x)) :
-- imply
  IsImmersionAt I J n f x := by
-- proof
  let _ : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let _ : CompleteSpace E'' := FiniteDimensional.complete 𝕜 E''
  change Function.Injective (mfderiv I J f x : E →L[𝕜] E'') at h_deriv
  apply manifold_isImmersionAt_of_injective_mfderiv_of_closedComplemented_range_path
    (E := E) (E' := E'') h_n h_fn h_deriv
  let L : E →L[𝕜] E'' := (mfderiv I J f x : E →L[𝕜] E'')
  change L.range.ClosedComplemented
  exact Submodule.ClosedComplemented.of_finiteDimensional _

/--
[immersionInj_iftHomeomorph](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev immersionInj_iftHomeomorph
  {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {g : E → F} {U : Set E} {a : E} {g' : E ≃L[𝕜] F}
  (hn : n ≥ 1) (hU : IsOpen U) (ha : a ∈ U) (hg : ContDiffOn 𝕜 n g U)
  (hderiv : HasFDerivAt g (g' : E →L[𝕜] F) a) :
  ∃ h : OpenPartialHomeomorph E F, a ∈ h.source ∧ h.source ⊆ U ∧
    ⇑h = g ∧ ContDiffOn 𝕜 n h h.source ∧ ContDiffOn 𝕜 n h.symm h.target :=
  main (𝕜 := 𝕜) (E := E) (F := F) (n := n) (g := g) (U := U) (a := a) (g' := g')
    (h_n := hn) (h_U := hU) (h_a := ha) (h_g := hg) (h_deriv := hderiv)

/--
[immersionInj_contDiffOn_writtenInExtChartAt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev immersionInj_contDiffOn_writtenInExtChartAt
  {𝕜 E E' H G M N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {x : M} (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y) :
  ∃ U : Set E, IsOpen U ∧ extChartAt I x x ∈ U ∧
    ContDiffOn 𝕜 n (writtenInExtChartAt I J x f) U :=
  immersionInj_contDiffOn_writtenInExtChartAt_path (𝕜 := 𝕜) (E := E) (E' := E')
    (H := H) (G := G) (M := M) (N := N) (I := I) (J := J) (n := n)
    (f := f) (x := x) (h_fn := hfn)

/--
[immersionInj_complementEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev immersionInj_complementEquiv
  {𝕜 E E' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  (L : E →L[𝕜] E') (hinj : Function.Injective L)
  (hcompl : L.range.ClosedComplemented) :
  ∃ e : (E × hcompl.complement) ≃L[𝕜] E',
    ∀ z, e z = L z.1 + z.2 :=
  immersionInj_complementEquiv_path (𝕜 := 𝕜) (E := E) (E' := E')
    (L := L) (h_inj := hinj) (h_compl := hcompl)

/--
[immersionInj_codChart](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev immersionInj_codChart
  {𝕜 E' F G N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} [IsManifold J n N]
  (q : OpenPartialHomeomorph F E') (e : F ≃L[𝕜] E')
  (hq : ContDiffOn 𝕜 n q q.source)
  (hqsymm : ContDiffOn 𝕜 n q.symm q.target) (y : N)
  (hyq : extChartAt J y y ∈ q.target) :
  ∃ c : OpenPartialHomeomorph N G, y ∈ c.source ∧
    c ∈ IsManifold.maximalAtlas J n N ∧
    ⇑(c.extend J) = e ∘ q.symm ∘ extChartAt J y :=
  immersionInj_codChart_path (𝕜 := 𝕜) (E' := E') (F := F) (G := G) (N := N)
    (J := J) (n := n) (q := q) (e := e) (h_q := hq) (h_qsymm := hqsymm)
    (y := y) (h_yq := hyq)

/--
[Manifold.IsImmersionAt.of_injective_mfderiv_of_closedComplemented_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev Manifold.IsImmersionAt.of_injective_mfderiv_of_closedComplemented_range
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E' G} [J.Boundaryless]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]
  {f : M → N}
  {x : M}
  (hn : n ≥ 1)
  (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
  (hderiv : Function.Injective (mfderiv I J f x : E →L[𝕜] E'))
  (hcompl : (mfderiv I J f x : E →L[𝕜] E').range.ClosedComplemented) :
  IsImmersionAt I J n f x :=
  manifold_isImmersionAt_of_injective_mfderiv_of_closedComplemented_range_path
    (h_n := hn) (h_fn := hfn) (h_deriv := hderiv) (h_compl := hcompl)

/--
[immersionAt_of_injective_mfderiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Geometry/Manifold/ImmersionOfInjectiveMFDeriv.lean)
-/
public abbrev MathlibExt.Geometry.Manifold.ImmersionOfInjectiveMFDerivWanted.immersionAt_of_injective_mfderiv
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {J : ModelWithCorners 𝕜 E'' G} [J.Boundaryless]
  {n : ℕ∞ω}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold I n M] [IsManifold J n N]
  {f : M → N}
  {x : M}
  (hn : n ≥ 1)
  (hfn : ∀ᶠ y in 𝓝 x, ContMDiffAt I J n f y)
  (hderiv : Function.Injective (mfderiv I J f x)) :
  IsImmersionAt I J n f x :=
  immersionAt_of_injective_mfderiv_path (𝕜 := 𝕜) (E := E) (E'' := E'')
    (H := H) (G := G) (I := I) (J := J) (n := n) (M := M) (N := N)
    (f := f) (x := x) (h_n := hn) (h_fn := hfn) (h_deriv := hderiv)


-- created on 2026-10-20
-- updated on 2026-12-21
