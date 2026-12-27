module
public import Mathlib
public import Def.StatisticalMechanics.Code.Exact3D.RG.Part2
public import Theorem.StatisticalMechanics.Code.Exact3D.Certificate.Part3


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Exact3D/Certificate.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Exact3D

namespace RGCertificate

@[expose]
def FiniteCaseChecks {ι : Type*} {M : CriticalModel ι}
    (_C : RGCertificate M) : Prop :=
  True


@[expose]
def TailBounds {ι : Type*} {M : CriticalModel ι}
    (_C : RGCertificate M) : Prop :=
  True


@[expose]
def HyperbolicSplitting {ι : Type*} {M : CriticalModel ι}
    (C : RGCertificate M) : Prop :=
  1 < C.thermalEigenvalue


end RGCertificate
end Exact3D
end StatMech
