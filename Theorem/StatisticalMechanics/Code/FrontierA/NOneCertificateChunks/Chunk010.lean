module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk010
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk010


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk010.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts20_checked :
    rawMomentVCounts 20 = generatedVCounts20 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts20_checked :
    rawMomentQCounts 20 = generatedQCounts20 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients20_checked :
    rawMomentStateCoefficientList 20 = generatedStateCoefficients20 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
