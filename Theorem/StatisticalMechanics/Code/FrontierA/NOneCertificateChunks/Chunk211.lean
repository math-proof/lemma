module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk211
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk211


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk211.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts422_checked :
    rawMomentVCounts 422 = generatedVCounts422 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts422_checked :
    rawMomentQCounts 422 = generatedQCounts422 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients422_checked :
    rawMomentStateCoefficientList 422 = generatedStateCoefficients422 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
