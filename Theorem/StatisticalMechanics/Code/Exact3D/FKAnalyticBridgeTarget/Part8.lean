module
import all Def.StatisticalMechanics.Code.Exact3D.FKAnalyticBridgeTarget.Part5
public import Theorem.StatisticalMechanics.Code.Exact3D.FKReparameterization.Part5
public import Theorem.StatisticalMechanics.Code.Exact3D.IsingBridgeTargets.Part17
public import Def.StatisticalMechanics.Code.Exact3D.FKAnalyticBridgeTarget.Part5


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Exact3D/FKAnalyticBridgeTarget.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Exact3D

namespace FKMassAnalyticRGToExponentTarget

variable {C : RGCertificate Ising3DModel}


@[simp] theorem toFKPowerLawTarget_toFKTarget
    (T : FKMassAnalyticRGToExponentTarget C) :
    T.toFKPowerLawTarget.toFKTarget = T.toFKTarget := by
  rfl


theorem hasCriticalNu
    (T : FKMassAnalyticRGToExponentTarget C) :
    HasCriticalNu Ising3DModel T.isingCorrelationLength
      C.predictedExponent :=
  T.toFKTarget.hasCriticalNu


theorem eventually_isingCorrelationLength_eq_liminfCorrelationLength
    (T : FKMassAnalyticRGToExponentTarget C) :
    ∀ᶠ β in nhdsWithin (Ising.betaC 3) (Set.Iio (Ising.betaC 3)),
      T.isingCorrelationLength β =
        liminfCorrelationLength Ising3DModel β ising3DOrigin
          ising3DXAxisRay :=
  T.toFKTarget.eventually_isingCorrelationLength_eq_liminfCorrelationLength


theorem rgToExponentBridge
    (T : FKMassAnalyticRGToExponentTarget C) :
    C.RGToExponentBridge T.isingCorrelationLength :=
  T.toFKTarget.rgToExponentBridge


theorem rgToExponentBridge_liminfCorrelationLength
    (T : FKMassAnalyticRGToExponentTarget C) :
    C.RGToExponentBridge
      (fun β : ℝ =>
        liminfCorrelationLength Ising3DModel β ising3DOrigin
          ising3DXAxisRay) :=
  T.toFKTarget.rgToExponentBridge_liminfCorrelationLength


theorem hasCriticalNu_liminfCorrelationLength
    (T : FKMassAnalyticRGToExponentTarget C) :
    HasCriticalNu Ising3DModel
      (fun β : ℝ =>
        liminfCorrelationLength Ising3DModel β ising3DOrigin
          ising3DXAxisRay)
      C.predictedExponent :=
  T.toFKTarget.hasCriticalNu_liminfCorrelationLength


theorem valid_of_checks
    (T : FKMassAnalyticRGToExponentTarget C)
    (hfinite : C.FiniteCaseChecks) (htail : C.TailBounds)
    (hfixed : C.FixedPointEnclosure) (hlinear : C.LinearizationEnclosure)
    (hhyperbolic : C.HyperbolicSplitting) (horbit : C.OrbitEntry) :
    C.Valid T.isingCorrelationLength :=
  T.toFKTarget.valid_of_checks hfinite htail hfixed hlinear hhyperbolic horbit


theorem valid_of_checks_liminfCorrelationLength
    (T : FKMassAnalyticRGToExponentTarget C)
    (hfinite : C.FiniteCaseChecks) (htail : C.TailBounds)
    (hfixed : C.FixedPointEnclosure) (hlinear : C.LinearizationEnclosure)
    (hhyperbolic : C.HyperbolicSplitting) (horbit : C.OrbitEntry) :
    C.Valid
      (fun β : ℝ =>
        liminfCorrelationLength Ising3DModel β ising3DOrigin
          ising3DXAxisRay) :=
  T.toFKTarget.valid_of_checks_liminfCorrelationLength
    hfinite htail hfixed hlinear hhyperbolic horbit


end FKMassAnalyticRGToExponentTarget
end Exact3D
end StatMech
