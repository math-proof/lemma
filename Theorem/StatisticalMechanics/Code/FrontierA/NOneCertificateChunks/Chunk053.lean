module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk053
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk053


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk053.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts106_checked :
    rawMomentVCounts 106 = generatedVCounts106 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts106_checked :
    rawMomentQCounts 106 = generatedQCounts106 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients106_checked :
    rawMomentStateCoefficientList 106 = generatedStateCoefficients106 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
