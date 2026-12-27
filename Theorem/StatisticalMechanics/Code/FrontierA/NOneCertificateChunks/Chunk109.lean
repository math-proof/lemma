module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk109
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk109


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk109.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts218_checked :
    rawMomentVCounts 218 = generatedVCounts218 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts218_checked :
    rawMomentQCounts 218 = generatedQCounts218 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients218_checked :
    rawMomentStateCoefficientList 218 = generatedStateCoefficients218 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
