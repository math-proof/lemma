module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk031
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk031


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk031.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts62_checked :
    rawMomentVCounts 62 = generatedVCounts62 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts62_checked :
    rawMomentQCounts 62 = generatedQCounts62 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients62_checked :
    rawMomentStateCoefficientList 62 = generatedStateCoefficients62 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
