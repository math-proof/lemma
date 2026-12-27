module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk198
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk198


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk198.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts396_checked :
    rawMomentVCounts 396 = generatedVCounts396 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts396_checked :
    rawMomentQCounts 396 = generatedQCounts396 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients396_checked :
    rawMomentStateCoefficientList 396 = generatedStateCoefficients396 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
