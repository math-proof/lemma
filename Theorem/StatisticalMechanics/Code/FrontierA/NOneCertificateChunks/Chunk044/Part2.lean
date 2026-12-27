module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk044.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk044.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk044.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts89_checked :
    rawMomentVCounts 89 = generatedVCounts89 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts89_checked :
    rawMomentQCounts 89 = generatedQCounts89 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients89_checked :
    rawMomentStateCoefficientList 89 = generatedStateCoefficients89 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
