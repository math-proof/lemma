module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Structure.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part3
public import Class.HasLagrangianIntersectionData.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian.HamiltonianDiffeomorphism
@[expose] public section
open DifferentialFormSpace


/-- Vanishing of Betti numbers of $L$ above its dimension: $b_i(L) = 0$ for $i > \dim L$. -/
class IsTransverseIntersection
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    (S : SymplecticManifold Ω_M VF_M)
    (L : CompactLagrangian S)
    (ψ : HamiltonianDiffeomorphism S) : Prop where
  jointly_spanning : ∀ (α : Ω_M 1),
    L.inclusion.pullback α = (0 : L.Ω_L 1) →
    L.inclusion.pullback (ψ.φ.pullback α) = (0 : L.Ω_L 1) →
    α = 0
