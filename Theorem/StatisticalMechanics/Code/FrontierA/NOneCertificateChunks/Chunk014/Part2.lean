module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk014.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk014.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk014.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts29_checked :
    rawMomentVCounts 29 = generatedVCounts29 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts29_checked :
    rawMomentQCounts 29 = generatedQCounts29 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients29_checked :
    rawMomentStateCoefficientList 29 = generatedStateCoefficients29 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
