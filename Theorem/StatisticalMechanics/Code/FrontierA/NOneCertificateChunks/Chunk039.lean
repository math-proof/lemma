module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk039
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk039


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk039.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts78_checked :
    rawMomentVCounts 78 = generatedVCounts78 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts78_checked :
    rawMomentQCounts 78 = generatedQCounts78 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients78_checked :
    rawMomentStateCoefficientList 78 = generatedStateCoefficients78 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
