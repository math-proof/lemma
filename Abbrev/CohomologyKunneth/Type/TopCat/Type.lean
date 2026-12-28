module
public import Abbrev.v1.Atlas.AlgebraicTopologyI.code.Section26
@[expose] public section
open CategoryTheory AlgebraicTopology Limits SingularCohomology


namespace CohomologyKunneth

/-- Auxiliary statement of the bijectivity of the Kronecker pairing
`H^n(X; R) → Hom_R(H_n(X; R), R)` when `R` is a PID and every singular homology
module of `X` is finitely generated and free. This is the universal coefficient
isomorphism in this special case. -/
abbrev totalDualHomology (R : Type) [CommRing R] (X : TopCat.{0}) : Type :=
  DirectSum ℕ (fun n => (singularHomologyModule R X n : Type) →ₗ[R] R)

end CohomologyKunneth
