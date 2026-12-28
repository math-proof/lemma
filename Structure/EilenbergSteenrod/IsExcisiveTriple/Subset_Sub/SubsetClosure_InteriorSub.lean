/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section11.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Algebra.Exact
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.Prod
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section11.Part3
@[expose] public section
open Set Topology


namespace EilenbergSteenrod

universe u
/-- A triple `(X, A, U)` with `U ⊆ A ⊆ X` is *excisive* if the closure of `U` lies inside
the interior of `A` (Definition 10.1). For such a triple, the excision inclusion
`(X − U, A − U) ↪ (X, A)` is required to be a homology isomorphism. -/
structure IsExcisiveTriple (P : TopPair) (U : Set P.space) : Prop where
  sub_mem : U ⊆ P.sub
  closure_sub_interior : closure U ⊆ interior P.sub

end EilenbergSteenrod
