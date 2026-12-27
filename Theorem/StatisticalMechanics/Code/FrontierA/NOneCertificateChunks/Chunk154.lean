module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk154
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk154


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk154.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts308_checked :
    rawMomentVCounts 308 = generatedVCounts308 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts308_checked :
    rawMomentQCounts 308 = generatedQCounts308 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients308_checked :
    rawMomentStateCoefficientList 308 = generatedStateCoefficients308 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
