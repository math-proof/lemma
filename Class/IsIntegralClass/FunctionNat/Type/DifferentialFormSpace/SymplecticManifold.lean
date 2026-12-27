module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
@[expose] public section
open DifferentialFormSpace


/-- The symplectic class $[\omega] \in H^2(M, \mathbb{R})$ is integral and
nontrivial: no integer multiple $k\omega$ ($k \neq 0$) is exact. This is the
hypothesis of the Kodaira embedding theorem. -/
class IsIntegralClass
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF) where
  not_exact : ∀ (α : Ω 1), inst.d α ≠ S.ω
  smul_not_exact : ∀ (k : ℤ), k ≠ 0 → ∀ (α : Ω 1), inst.d α ≠ k • S.ω
