module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk112
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk112


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk112.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts224_checked :
    rawMomentVCounts 224 = generatedVCounts224 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts224_checked :
    rawMomentQCounts 224 = generatedQCounts224 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients224_checked :
    rawMomentStateCoefficientList 224 = generatedStateCoefficients224 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
