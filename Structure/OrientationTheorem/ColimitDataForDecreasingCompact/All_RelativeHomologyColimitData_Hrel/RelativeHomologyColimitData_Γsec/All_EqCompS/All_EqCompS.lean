/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section32.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section30.Part4
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section30
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section32
public import Structure.OrientationTheorem.RelativeMVSequenceData.All_FunctionHrel_Union.All_Function_Hrel_Inter.All_FunctionHrelS.All_ExactMvδ_q_Mvα_q.All_ExactMvα_q_Mvβ_q.FunctionΓsec_ProdΓsecS.FunctionProdΓsecS_ΓsecInter.All_ImpEqS_0.ExactSecαSecβ.EqCompS.EqCompS
public import Structure.OrientationTheorem.RelativeHomologyColimitData.All_Function.All_Function_Function.All_EqComp.All_Any_Eq.All_Imp_Any_Eq_0
@[expose] public section
open Set Function


namespace OrientationTheorem

variable {M : Type*} [TopologicalSpace M]
/-- Bundle of all colimit data needed for the `orientation_theorem_iInter`
proof at a single decreasing compact sequence: per-degree
`RelativeHomologyColimitData` for `Hrel q`, one for `Γsec`, and the
compatibility of `jMap` with the restriction and transition maps. -/
structure ColimitDataForDecreasingCompact {M : Type*} [TopologicalSpace M]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (A : ℕ → Set M)
    (Hrel : ℕ → Set M → Type*)
    [∀ q K, AddCommGroup (Hrel q K)]
    (Γsec : Set M → Type*)
    [∀ K, AddCommGroup (Γsec K)]
    (jMap : (K : Set M) → Hrel n K →+ Γsec K) where
  colH : ∀ q, RelativeHomologyColimitData A (Hrel q)
  colΓ : RelativeHomologyColimitData A Γsec
  hjMap_ρ : ∀ i, (colΓ.ρ i).comp (jMap (A i)) = (jMap (⋂ j, A j)).comp ((colH n).ρ i)
  hjMap_φ : ∀ i j (hij : i ≤ j),
    (colΓ.φ i j hij).comp (jMap (A i)) = (jMap (A j)).comp ((colH n).φ i j hij)

end OrientationTheorem
