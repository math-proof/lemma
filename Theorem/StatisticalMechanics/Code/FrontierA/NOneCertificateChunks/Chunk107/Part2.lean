module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk107.Part2
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk107.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk107.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts215_checked :
    rawMomentVCounts 215 = generatedVCounts215 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts215_checked :
    rawMomentQCounts 215 = generatedQCounts215 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients215_checked :
    rawMomentStateCoefficientList 215 = generatedStateCoefficients215 := by
  native_decide


end StatMech.FrontierA.NOneSymmetricMeanCertificate
