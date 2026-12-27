module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk084.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk084.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk084.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts169_checked :
    rawMomentVCounts 169 = generatedVCounts169 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts169_checked :
    rawMomentQCounts 169 = generatedQCounts169 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients169_checked :
    rawMomentStateCoefficientList 169 = generatedStateCoefficients169 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
