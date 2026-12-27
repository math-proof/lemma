module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk054.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk054.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk054.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts109_checked :
    rawMomentVCounts 109 = generatedVCounts109 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts109_checked :
    rawMomentQCounts 109 = generatedQCounts109 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients109_checked :
    rawMomentStateCoefficientList 109 = generatedStateCoefficients109 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
