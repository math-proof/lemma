module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk131
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk131


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk131.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts262_checked :
    rawMomentVCounts 262 = generatedVCounts262 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts262_checked :
    rawMomentQCounts 262 = generatedQCounts262 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients262_checked :
    rawMomentStateCoefficientList 262 = generatedStateCoefficients262 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
