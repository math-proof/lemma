module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk140.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk140.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk140.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts281_checked :
    rawMomentVCounts 281 = generatedVCounts281 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts281_checked :
    rawMomentQCounts 281 = generatedQCounts281 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients281_checked :
    rawMomentStateCoefficientList 281 = generatedStateCoefficients281 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
