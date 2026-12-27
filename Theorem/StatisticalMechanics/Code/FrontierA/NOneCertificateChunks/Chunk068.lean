module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk068
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk068


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk068.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts136_checked :
    rawMomentVCounts 136 = generatedVCounts136 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts136_checked :
    rawMomentQCounts 136 = generatedQCounts136 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients136_checked :
    rawMomentStateCoefficientList 136 = generatedStateCoefficients136 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
