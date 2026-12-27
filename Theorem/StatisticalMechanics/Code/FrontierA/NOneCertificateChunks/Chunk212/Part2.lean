module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk212.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk212.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk212.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts425_checked :
    rawMomentVCounts 425 = generatedVCounts425 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts425_checked :
    rawMomentQCounts 425 = generatedQCounts425 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients425_checked :
    rawMomentStateCoefficientList 425 = generatedStateCoefficients425 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
