module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk059
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk059


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk059.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts118_checked :
    rawMomentVCounts 118 = generatedVCounts118 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts118_checked :
    rawMomentQCounts 118 = generatedQCounts118 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients118_checked :
    rawMomentStateCoefficientList 118 = generatedStateCoefficients118 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
