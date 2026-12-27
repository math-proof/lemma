module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk201
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk201


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk201.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts402_checked :
    rawMomentVCounts 402 = generatedVCounts402 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts402_checked :
    rawMomentQCounts 402 = generatedQCounts402 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients402_checked :
    rawMomentStateCoefficientList 402 = generatedStateCoefficients402 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
