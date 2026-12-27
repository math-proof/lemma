module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk179
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk179


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk179.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts358_checked :
    rawMomentVCounts 358 = generatedVCounts358 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts358_checked :
    rawMomentQCounts 358 = generatedQCounts358 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients358_checked :
    rawMomentStateCoefficientList 358 = generatedStateCoefficients358 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
