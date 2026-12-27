module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk225
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk225


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk225.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts450_checked :
    rawMomentVCounts 450 = generatedVCounts450 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts450_checked :
    rawMomentQCounts 450 = generatedQCounts450 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients450_checked :
    rawMomentStateCoefficientList 450 = generatedStateCoefficients450 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
