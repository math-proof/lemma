module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk129
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk129


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk129.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts258_checked :
    rawMomentVCounts 258 = generatedVCounts258 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts258_checked :
    rawMomentQCounts 258 = generatedQCounts258 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients258_checked :
    rawMomentStateCoefficientList 258 = generatedStateCoefficients258 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
