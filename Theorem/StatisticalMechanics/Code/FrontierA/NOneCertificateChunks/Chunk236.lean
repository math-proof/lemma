module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk236
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk236


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk236.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts472_checked :
    rawMomentVCounts 472 = generatedVCounts472 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts472_checked :
    rawMomentQCounts 472 = generatedQCounts472 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients472_checked :
    rawMomentStateCoefficientList 472 = generatedStateCoefficients472 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
