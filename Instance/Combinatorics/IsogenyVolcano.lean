/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/IsogenyVolcano.lean -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Theorem.Combinatorics.IsogenyVolcano
public import Structure.IsogenyVolcano.Prime.Type.Fintype.DecidableEq.Multigraph.Nat.Function_FinAddDepth1.SurjectiveLevel.Nat.LeSurfaceDegree2.All_ImpEqS.All_ImpGtLevel_0EqDegreeOnGraph_Fun_EqAdd_1.All_Imp_OrAndEqSLevel_0OrEqSAdd_1.All_ImpLtLevel_DepthEqDegreeGraph_Add_1.IsConnected

@[expose] public section

set_option autoImplicit false

open BigOperators

/-!
# Isogeny volcanoes on multigraphs

This file defines symmetric multigraphs by edge multiplicity and the combinatorial structure of
an isogeny volcano. Loops are permitted. The degree counts a loop's multiplicity once, following
the outgoing-isogeny convention rather than the convention where an undirected loop counts twice.
-/


instance {ℓ : ℕ} (C : IsogenyVolcano ℓ) : Fintype C.V :=
  C.instFintype

instance {ℓ : ℕ} (C : IsogenyVolcano ℓ) : DecidableEq C.V :=
  C.instDecEq

