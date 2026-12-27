module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk016
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk016


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk016.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts32_checked :
    rawMomentVCounts 32 = generatedVCounts32 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts32_checked :
    rawMomentQCounts 32 = generatedQCounts32 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients32_checked :
    rawMomentStateCoefficientList 32 = generatedStateCoefficients32 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
