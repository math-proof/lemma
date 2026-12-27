module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk012
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk012


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk012.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts24_checked :
    rawMomentVCounts 24 = generatedVCounts24 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts24_checked :
    rawMomentQCounts 24 = generatedQCounts24 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients24_checked :
    rawMomentStateCoefficientList 24 = generatedStateCoefficients24 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
