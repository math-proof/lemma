module
public import Mathlib.Data.Nat.Choose.Basic
public import Std.Data.TreeMap.Basic
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part2
open Std


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsingSurfaceTensionNOneCertificateCore.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

namespace NOneSymmetricMeanCertificate


instance : Add BiPoly := ⟨BiPoly.add⟩

instance : Neg BiPoly := ⟨BiPoly.neg⟩

instance : Sub BiPoly := ⟨BiPoly.sub⟩

instance : Mul BiPoly := ⟨BiPoly.mul⟩

end NOneSymmetricMeanCertificate
end StatMech.FrontierA
