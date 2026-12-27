/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec24RiemannRochSerre.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Structure.v1.Atlas.AlgebraicGeometryI.code.SerreDualityStatement
public import Theorem.Scheme.Atlas.v1.AlgebraicGeometryI.code.SerreDualityStatement
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec24RiemannRochSerre.Part2
@[expose] public section


namespace Lec24

/-- Cohomological consequence of Grothendieck-Birkhoff: every locally free sheaf on `ℙ¹`
matches the cohomology data of a unique split bundle with the right rank and degree. -/
structure LocallyFreeSheafData where
  rk : ℕ
  deg : ℤ
  h0 : ℕ
  h1 : ℕ

end Lec24
