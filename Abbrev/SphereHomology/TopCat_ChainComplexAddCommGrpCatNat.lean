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
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part10
@[expose] public section


namespace SphereHomology

open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI in
open AlgebraicTopology in
/-- Local copy of `singularChainZ` in the `SphereHomology` namespace: the integer singular
chain complex functor `X ↦ C_*(X; ℤ)`. -/
noncomputable abbrev singularChainZF : TopCat.{0} ⥤ ChainComplex AddCommGrpCat ℕ :=
  (singularChainComplexFunctor.{0} AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

end SphereHomology
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI


namespace SphereHomology

/-- Local copy of `singularChainZF` in the suspension-isomorphism proof. -/
noncomputable abbrev suspSingularChainZF : TopCat.{0} ⥤ ChainComplex AddCommGrpCat ℕ :=
  singularChainZF

end SphereHomology
