module
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.Lec2OpenSubvariety
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory TopologicalSpace


/--
[isAlgebraicVariety_openSubscheme](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec2OpenSubvariety.lean)
-/
@[path]
private lemma main
  {k : Type u} [Field k]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsAlgebraicVariety k X]
  {U : X.Opens} :
-- imply
  IsAlgebraicVariety k (↑U : Scheme.{u}) := by
-- proof
  have hX : IsAlgebraicVariety k X := inferInstance
  have hred : IsReduced X := hX.isReduced
  refine ⟨?_, ?_, ?_⟩
  · exact isReduced_of_isOpenImmersion U.ι
  ·
    show LocallyOfFiniteType (U.ι ≫ (X ↘ Spec (.of k)))
    exact locallyOfFiniteType_comp U.ι (X ↘ Spec (.of k))
  ·
    have hnoeth : IsLocallyNoetherian X :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (X ↘ Spec (.of k))
        hX.locallyOfFiniteType inferInstance
    have : CompactSpace X := by
      obtain ⟨ι, hfin, V, haffine, hcov⟩ := hX.hasFiniteAffineCover
      rw [← isCompact_univ_iff]
      have hcov' : (⋃ i, (V i : Set X)) = Set.univ := by
        rw [← Opens.coe_iSup]; simp [hcov]
      rw [← hcov']
      exact isCompact_iUnion fun i => by
        have : IsNoetherianRing Γ(X, V i) :=
          IsLocallyNoetherian.component_noetherian ⟨V i, haffine i⟩
        have : NoetherianSpace (V i) := noetherianSpace_of_isAffineOpen (V i) (haffine i)
        rw [isCompact_iff_compactSpace]
        have : NoetherianSpace ((V i).1 : Set X) := ‹NoetherianSpace (V i)›
        infer_instance
    have : IsNoetherian X := ⟨⟩
    have : NoetherianSpace X := IsNoetherian.noetherianSpace
    have : NoetherianSpace (↑U : Scheme.{u}) := NoetherianSpace.set (U : Set X)
    have : CompactSpace (↑U : Scheme.{u}) := NoetherianSpace.compactSpace _
    let 𝒰 := (↑U : Scheme.{u}).affineCover.finiteSubcover
    refine ⟨𝒰.I₀, Fintype.ofFinite _, fun i => (𝒰.f i).opensRange,
      fun i => ?_, 𝒰.iSup_opensRange⟩
    have : IsAffine (𝒰.X i) := by
      rw [(↑U : Scheme.{u}).affineCover.finiteSubcover_X i]
      exact Scheme.isAffine_affineCover _ _
    exact isAffineOpen_opensRange (𝒰.f i)


-- created on 2026-10-23
-- updated on 2026-12-05
