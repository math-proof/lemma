module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk088
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk088


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk088.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts176_checked :
    rawMomentVCounts 176 = generatedVCounts176 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts176_checked :
    rawMomentQCounts 176 = generatedQCounts176 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients176_checked :
    rawMomentStateCoefficientList 176 = generatedStateCoefficients176 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
