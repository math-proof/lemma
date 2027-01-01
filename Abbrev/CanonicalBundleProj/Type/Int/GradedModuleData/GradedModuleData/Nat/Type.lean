module
public import Structure.v1.Atlas.AlgebraicGeometryI.code.QCohProjective
@[expose] public section


namespace CanonicalBundleProj

open QCohProjective in
/-- Type of graded `k`-linear maps in fixed degree `d` between two graded modules `M`, `N`. -/
abbrev GrLinMap.{u} (k : Type u) [Field k] (n : ℕ) (M N : GradedModuleData.{u, u} k n) (d : ℤ) : Type u :=
  @LinearMap k k _ _ (RingHom.id k) (M.component d) (N.component d)
    (M.instACG d).toAddCommMonoid (N.instACG d).toAddCommMonoid (M.instMod d) (N.instMod d)

open QCohProjective in
/-- Type of graded `k`-linear equivalences in degree `d` between two graded modules `M`, `N`. -/
abbrev GrLinEquiv.{u} (k : Type u) [Field k] (n : ℕ) (M N : GradedModuleData.{u, u} k n) (d : ℤ) : Type u :=
  @LinearEquiv k k _ _ (RingHom.id k) (RingHom.id k)
    ⟨RingHom.id_comp _, RingHom.comp_id _⟩ ⟨RingHom.id_comp _, RingHom.comp_id _⟩
    (M.component d) (N.component d)
    (M.instACG d).toAddCommMonoid (N.instACG d).toAddCommMonoid (M.instMod d) (N.instMod d)

end CanonicalBundleProj
