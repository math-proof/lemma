/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/FunctionFieldEquiv.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part10
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CurveTheory
public import Instance.v1.Atlas.ArithmeticGeometry.code.FunctionFieldEquiv.Part2
@[expose] public section
open AlgebraicGeometry CategoryTheory


namespace ArithmeticGeometry.Thm19_2

universe u
variable (k : Type u) [Field k] [PerfectField k]
structure SmProjCurve where
  toScheme : Scheme.{u}
  structureMorphism : toScheme ⟶ Spec (.of k)
  [isIntegral : IsIntegral toScheme]
  [isProper : IsProper structureMorphism]
  [isSmooth : SmoothOfRelativeDimension 1 structureMorphism]

attribute [instance] SmProjCurve.isIntegral SmProjCurve.isProper SmProjCurve.isSmooth

end ArithmeticGeometry.Thm19_2
