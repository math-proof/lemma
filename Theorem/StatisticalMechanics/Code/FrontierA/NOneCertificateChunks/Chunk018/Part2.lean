module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk018.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk018.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk018.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts37_checked :
    rawMomentVCounts 37 = generatedVCounts37 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts37_checked :
    rawMomentQCounts 37 = generatedQCounts37 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients37_checked :
    rawMomentStateCoefficientList 37 = generatedStateCoefficients37 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
