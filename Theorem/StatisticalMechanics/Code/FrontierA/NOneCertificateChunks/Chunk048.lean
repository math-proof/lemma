module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk048
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk048


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk048.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts96_checked :
    rawMomentVCounts 96 = generatedVCounts96 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts96_checked :
    rawMomentQCounts 96 = generatedQCounts96 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients96_checked :
    rawMomentStateCoefficientList 96 = generatedStateCoefficients96 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
