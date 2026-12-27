module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk116
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk116


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk116.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts232_checked :
    rawMomentVCounts 232 = generatedVCounts232 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts232_checked :
    rawMomentQCounts 232 = generatedQCounts232 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients232_checked :
    rawMomentStateCoefficientList 232 = generatedStateCoefficients232 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
