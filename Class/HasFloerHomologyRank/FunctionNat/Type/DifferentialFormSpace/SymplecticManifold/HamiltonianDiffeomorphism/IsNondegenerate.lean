module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Structure.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part2
@[expose] public section
open DifferentialFormSpace


/-- The graded and total ranks $\dim HF^i$ and $\sum_i \dim HF^i$ of Floer homology. -/
class HasFloerHomologyRank
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF)
    (f : HamiltonianDiffeomorphism S)
    [hnd : IsNondegenerate S f] where
  floerRank : ℕ → ℕ
  totalFloerRank : ℕ
