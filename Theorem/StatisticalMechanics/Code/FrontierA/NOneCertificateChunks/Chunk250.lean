module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk250
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk250


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk250.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts500_checked :
    rawMomentVCounts 500 = generatedVCounts500 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts500_checked :
    rawMomentQCounts 500 = generatedQCounts500 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients500_checked :
    rawMomentStateCoefficientList 500 = generatedStateCoefficients500 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
