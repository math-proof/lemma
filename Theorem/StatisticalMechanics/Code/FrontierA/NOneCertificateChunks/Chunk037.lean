module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk037
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk037


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk037.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts74_checked :
    rawMomentVCounts 74 = generatedVCounts74 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts74_checked :
    rawMomentQCounts 74 = generatedQCounts74 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients74_checked :
    rawMomentStateCoefficientList 74 = generatedStateCoefficients74 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
