module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk014
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk014


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk014.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts28_checked :
    rawMomentVCounts 28 = generatedVCounts28 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts28_checked :
    rawMomentQCounts 28 = generatedQCounts28 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients28_checked :
    rawMomentStateCoefficientList 28 = generatedStateCoefficients28 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
