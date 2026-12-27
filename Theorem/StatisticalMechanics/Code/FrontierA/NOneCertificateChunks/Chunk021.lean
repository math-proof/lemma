module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk021
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk021


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk021.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts42_checked :
    rawMomentVCounts 42 = generatedVCounts42 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts42_checked :
    rawMomentQCounts 42 = generatedQCounts42 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients42_checked :
    rawMomentStateCoefficientList 42 = generatedStateCoefficients42 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
