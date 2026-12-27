module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk244
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk244


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk244.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts488_checked :
    rawMomentVCounts 488 = generatedVCounts488 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts488_checked :
    rawMomentQCounts 488 = generatedQCounts488 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients488_checked :
    rawMomentStateCoefficientList 488 = generatedStateCoefficients488 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
