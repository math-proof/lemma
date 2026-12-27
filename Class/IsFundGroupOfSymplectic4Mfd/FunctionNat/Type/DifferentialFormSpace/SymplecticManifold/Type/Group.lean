module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part4
public import Class.IsFinitelyPresented.Type.Group
@[expose] public section
open DifferentialFormSpace


/-- The group $G$ is the fundamental group $\pi_1$ of the compact symplectic 4-manifold
$S$: $S$ is finitely presented, admits a compatible almost complex structure, and
there is a group isomorphism $\pi_1(S) \cong G$. -/
class IsFundGroupOfSymplectic4Mfd
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF)
    (G : Type*) [Group G] where
  fp : IsFinitelyPresented G
  has_acs : ∃ (J : AlmostComplexStr (inst := inst)), IsCompatibleACS S J
  π₁ : Type*
  grp_π₁ : Group π₁
  iso : @MulEquiv π₁ G grp_π₁.toMul _
