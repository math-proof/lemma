module
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvarianceTopCat
public import Mathlib.Algebra.Homology.AlternatingConst
public import Def.v1.Atlas.AlgebraicTopologyI.code.ContractibleHomology.Part2
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.ContractibleHomology
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part2
public import Instance.CoeSort.Brace.Type
public import Instance.TopologicalSpace.Type
@[expose] public section
open CategoryTheory


namespace HomotopyCategory.HoTop

/-- Categorical data on `HoTop`: morphisms `X ⟶ Y` are homotopy classes of continuous
maps, identities are the classes of `id`, and composition is induced from composition
of representatives (well-defined because homotopy is compatible with composition). -/
instance : CategoryStruct HoTop.{u₀} where
  Hom X Y := Quotient (homotopicSetoid X Y)
  id X := ⟦ContinuousMap.id X⟧
  comp := Quotient.map₂ (fun f g => g.comp f)
    (fun _ _ hf _ _ hg => hg.comp hf)

end HomotopyCategory.HoTop
