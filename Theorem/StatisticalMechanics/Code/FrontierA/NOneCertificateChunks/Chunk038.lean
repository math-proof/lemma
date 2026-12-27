module
public import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public meta import Def.StatisticalMechanics.Code.FrontierA.IsingSurfaceTensionNOneCertificateCore.Part3
public import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk038
public meta import Def.StatisticalMechanics.Code.FrontierA.NOneCertificateChunks.Chunk038


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/NOneCertificateChunks/Chunk038.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA.NOneSymmetricMeanCertificate

set_option maxRecDepth 1000000 in
theorem vCounts76_checked :
    rawMomentVCounts 76 = generatedVCounts76 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem qCounts76_checked :
    rawMomentQCounts 76 = generatedQCounts76 := by
  native_decide

set_option maxRecDepth 1000000 in
theorem stateCoefficients76_checked :
    rawMomentStateCoefficientList 76 = generatedStateCoefficients76 := by
  native_decide

end StatMech.FrontierA.NOneSymmetricMeanCertificate
