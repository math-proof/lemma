module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk194
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk194


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk194.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts388_checked :
    rawMomentVCounts 388 = generatedVCounts388 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts388_checked :
    rawMomentQCounts 388 = generatedQCounts388 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients388_checked :
    rawMomentStateCoefficientList 388 = generatedStateCoefficients388 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
