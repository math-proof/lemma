module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part2
@[expose] public section
open DifferentialFormSpace


/-- Betti-number data for a manifold of dimension `manifoldDim`: total Betti number
$\sum_{i=0}^{\dim M} b_i(M)$ packaged with the cohomology groups. -/
class HasBettiNumbers
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    extends @HasCohomology Ω VF inst where
  manifoldDim : ℕ
  totalBetti : ℕ
  totalBetti_eq : totalBetti = (Finset.range (manifoldDim + 1)).sum
    (fun i => @Module.finrank ℝ (H i) _ (H_addCommGroup i).toAddCommMonoid (H_module i))
