module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk074
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk074


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk074.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts148_checked :
    rawMomentVCounts 148 = generatedVCounts148 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts148_checked :
    rawMomentQCounts 148 = generatedQCounts148 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients148_checked :
    rawMomentStateCoefficientList 148 = generatedStateCoefficients148 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
