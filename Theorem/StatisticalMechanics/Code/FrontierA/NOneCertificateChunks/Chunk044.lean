module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk044
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk044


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
theorem vCounts88_checked :
    rawMomentVCounts 88 = generatedVCounts88 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts88_checked :
    rawMomentQCounts 88 = generatedQCounts88 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients88_checked :
    rawMomentStateCoefficientList 88 = generatedStateCoefficients88 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
