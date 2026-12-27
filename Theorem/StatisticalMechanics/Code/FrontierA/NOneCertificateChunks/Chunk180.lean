module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk180
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk180


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk180.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts360_checked :
    rawMomentVCounts 360 = generatedVCounts360 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts360_checked :
    rawMomentQCounts 360 = generatedQCounts360 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients360_checked :
    rawMomentStateCoefficientList 360 = generatedStateCoefficients360 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
