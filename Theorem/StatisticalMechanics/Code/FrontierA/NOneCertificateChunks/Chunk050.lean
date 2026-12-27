module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk050
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk050


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk050.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts100_checked :
    rawMomentVCounts 100 = generatedVCounts100 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts100_checked :
    rawMomentQCounts 100 = generatedQCounts100 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients100_checked :
    rawMomentStateCoefficientList 100 = generatedStateCoefficients100 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
