module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk179.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk179.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk179.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts359_checked :
    rawMomentVCounts 359 = generatedVCounts359 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts359_checked :
    rawMomentQCounts 359 = generatedQCounts359 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients359_checked :
    rawMomentStateCoefficientList 359 = generatedStateCoefficients359 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
