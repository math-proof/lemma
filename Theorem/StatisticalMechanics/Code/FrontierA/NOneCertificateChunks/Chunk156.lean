module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk156
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk156


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk156.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts312_checked :
    rawMomentVCounts 312 = generatedVCounts312 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts312_checked :
    rawMomentQCounts 312 = generatedQCounts312 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients312_checked :
    rawMomentStateCoefficientList 312 = generatedStateCoefficients312 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
