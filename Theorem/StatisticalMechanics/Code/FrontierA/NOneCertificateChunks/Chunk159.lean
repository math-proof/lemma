module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk159
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk159


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk159.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts318_checked :
    rawMomentVCounts 318 = generatedVCounts318 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts318_checked :
    rawMomentQCounts 318 = generatedQCounts318 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients318_checked :
    rawMomentStateCoefficientList 318 = generatedStateCoefficients318 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
