module
public import Class.v1.Atlas.AlgebraicGeometryI.code.Lec7Products
@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


namespace Lec7Products

/-- `Proj 𝒜` is projective via the identity closed immersion. -/
noncomputable instance proj_isProjective
    {A : Type} {σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    Scheme.IsProjective (Proj 𝒜) where
  exists_closedImmersion_into_proj :=
    ⟨A, σ, inferInstance, inferInstance, inferInstance, 𝒜, inferInstance,
     𝟙 (Proj 𝒜), inferInstance⟩

end Lec7Products
