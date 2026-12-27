module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk178
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk178


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk178.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts356_checked :
    rawMomentVCounts 356 = generatedVCounts356 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts356_checked :
    rawMomentQCounts 356 = generatedQCounts356 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients356_checked :
    rawMomentStateCoefficientList 356 = generatedStateCoefficients356 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
