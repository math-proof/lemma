module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk083
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk083


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk083.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts166_checked :
    rawMomentVCounts 166 = generatedVCounts166 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts166_checked :
    rawMomentQCounts 166 = generatedQCounts166 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients166_checked :
    rawMomentStateCoefficientList 166 = generatedStateCoefficients166 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
