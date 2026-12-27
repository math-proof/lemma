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
public import Instance.CategoryStruct.HoTop
@[expose] public section
open CategoryTheory


namespace HomotopyCategory.HoTop

/-- `HoTop` is a category: composition is associative and the homotopy classes of
identities act as left and right units. -/
instance : Category HoTop.{u₀} where
  id_comp f := by
    induction f using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.id_comp _)
  comp_id f := by
    induction f using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.comp_id _)
  assoc f g h := by
    induction f using Quotient.ind
    induction g using Quotient.ind
    induction h using Quotient.ind
    exact congr_arg (⟦·⟧) (ContinuousMap.comp_assoc _ _ _)

end HomotopyCategory.HoTop
