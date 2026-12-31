module
public import Mathlib
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section5
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.LocalityPrinciple
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part6
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part5
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part17
public import Abbrev.BrouwerFixedPoint.SetEuclideanSpaceRealFin.Nat
public import Structure.BrouwerFixedPoint.IsRetraction.Continuous.All_ImpInS.All_ImpIn_Sphere_Eq
@[expose] public section


namespace BrouwerFixedPoint

open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI in
/-- The functor `H_k(−; ℤ) : TopCat → AddCommGrpCat`, packaged for use in the Brouwer proof. -/
noncomputable abbrev homFunctorZ (k : ℕ) : TopCat.{0} ⥤ AddCommGrpCat :=
  (AlgebraicTopology.singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)

end BrouwerFixedPoint
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI


namespace BrouwerFixedPoint

/-- The functor `Top ⥤ AddCommGrp` sending a space `X` to its `n`-th singular homology group
$H_n(X; \mathbb{Z})$ with integer coefficients. -/
noncomputable abbrev homologyFunctorZ (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat :=
  homFunctorZ n

end BrouwerFixedPoint
