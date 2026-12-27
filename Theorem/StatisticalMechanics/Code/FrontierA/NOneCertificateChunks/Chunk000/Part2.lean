module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk000.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk000.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk000.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts1_checked :
    rawMomentVCounts 1 = generatedVCounts1 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts1_checked :
    rawMomentQCounts 1 = generatedQCounts1 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients1_checked :
    rawMomentStateCoefficientList 1 = generatedStateCoefficients1 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
