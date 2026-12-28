module
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialKacWardFormanProduct
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialCellularRibbonDuality.Part2
public import Theorem.StatisticalMechanics.Code.FrontierA.IsoradialKacWardRibbonIdentification.Part6
public import Structure.StatMech.FrontierA.CriticalIsoradialEmbeddingRibbonCertificate.GenusZeroOneRibbonComponentIdentificationComponent.CriticalKacWardRibbonCoefficientIdentification_CharacterKacWardThetaEdgeExceptional


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/IsoradialKacWardRibbonIdentification.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open Finset

open scoped BigOperators

variable {V E D Q : Type*} [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D]
  [Fintype Q] [DecidableEq Q]


theorem CriticalIsoradialEmbeddingRibbonCertificate.det_eq_laplacian
    {Component : Type*} [Fintype Component] [DecidableEq Component]
    (R : RibbonPermutationSystem E D) (C : CellularRibbonDualData R)
    (character : forall F : Finset E,
      Fin (R.boundaryComponents F) -> Complex)
    (kacWard : Matrix Q Q Complex)
    (thetaVertex : V -> V -> Real) (thetaEdge : E -> Real)
    (transport : V -> V -> Complex) (exceptional : V -> Bool)
    (certificate : CriticalIsoradialEmbeddingRibbonCertificate Component
      R C character kacWard thetaVertex thetaEdge transport exceptional) :
    (1 - kacWard).det =
      (-1 : Complex) ^ coneExceptionCount exceptional *
        kwEulerPowerPrefactor (Fintype.card V) (Fintype.card E) *
        kwLaplacianEdgePrefactor thetaEdge *
        (finiteTwistedLaplacian
          (isoradialLaplacianConductance thetaVertex) transport).det :=
  criticalKacWard_det_eq_laplacian_of_localIdentifications
    R C character kacWard thetaVertex thetaEdge transport exceptional
      certificate.componentIdentification
      certificate.coefficientIdentification

end StatMech.FrontierA
