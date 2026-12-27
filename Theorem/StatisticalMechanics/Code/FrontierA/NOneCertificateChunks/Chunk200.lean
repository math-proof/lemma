module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk200
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk200


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk200.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts400_checked :
    rawMomentVCounts 400 = generatedVCounts400 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts400_checked :
    rawMomentQCounts 400 = generatedQCounts400 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients400_checked :
    rawMomentStateCoefficientList 400 = generatedStateCoefficients400 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
