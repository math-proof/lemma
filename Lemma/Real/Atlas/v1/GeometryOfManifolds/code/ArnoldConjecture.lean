module
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture
open DifferentialFormSpace


/--
[HamiltonianDiffeomorphism.preserves_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ArnoldConjecture.lean)
-/
@[path]
private lemma main
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {S : SymplecticManifold Ω VF}
  {f : HamiltonianDiffeomorphism S} :
-- imply
  f.φ.pullback S.ω = S.ω :=
-- proof
  Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields.hamiltonian_flow_preserves_symplectic_form
    f.hv (flow := f.flow) (t := 1)


-- created on 2026-10-23
-- updated on 2026-12-27
