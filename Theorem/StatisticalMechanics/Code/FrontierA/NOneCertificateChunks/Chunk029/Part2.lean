module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk029.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk029.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk029.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts59_checked :
    rawMomentVCounts 59 = generatedVCounts59 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts59_checked :
    rawMomentQCounts 59 = generatedQCounts59 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients59_checked :
    rawMomentStateCoefficientList 59 = generatedStateCoefficients59 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
