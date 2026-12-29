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
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part16
public import Instance.Finite.Sphere0
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI
public section
noncomputable section


/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section10.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace SphereHomology

open AlgebraicTopology

/-- `S^0` is totally disconnected (discrete two-point space). -/

instance sphere_zero_totallyDisconnected : TotallyDisconnectedSpace (Sphere 0) := by
  haveI : T1Space (Sphere 0) := by
    show T1Space ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    infer_instance
  haveI : DiscreteTopology (Sphere 0) := Finite.instDiscreteTopology
  infer_instance

end SphereHomology
