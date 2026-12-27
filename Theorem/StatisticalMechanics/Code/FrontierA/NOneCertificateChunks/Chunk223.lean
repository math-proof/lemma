module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk223
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk223


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk223.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts446_checked :
    rawMomentVCounts 446 = generatedVCounts446 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts446_checked :
    rawMomentQCounts 446 = generatedQCounts446 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients446_checked :
    rawMomentStateCoefficientList 446 = generatedStateCoefficients446 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
