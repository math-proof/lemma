/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexSmallIncidenceEnumeration.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.StatMech.Universality.HexFiniteStripCoreOrientation.Function_FunctionFin3Int.All_Eq_MulDiv12HexUnitHeading.HexIncidence.EqHexFiniteStripPhysicalStartFiber_BraceStartIncidence.EqMid_VtxStartIncidenceEdge_Start.EqHeadingVtxStartIncidenceEdge_4.Int.Int.Int.Int.All_ImpIn_BottomSides_EqHeadingVtx_Edge_HeadL.All_ImpIn_SlantPlusSides_EqHeadingVtx_Edge_HeadTp.All_ImpIn_SlantMinusSides_EqHeadingVtx_Edge_HeadTm.All_ImpIn_TopSides_EqHeadingVtx_Edge_HeadU
@[expose] public section


namespace StatMech.Universality

open Complex HexWalk Set
open scoped BigOperators
structure HexFiniteStripFourPhaseLiftData
    {V : Type*} [DecidableEq V]
    {R : HexFiniteRegion} {h0 : ℤ} {D : HexDomain V}
    {P : D.InteriorPairing}
    {C : HexFiniteStripBoundaryCore R h0 D P}
    (O : HexFiniteStripCoreOrientation C) (G : HexRegion) where
  start_eq : G.start = R.start
  class_eq : ∀ e ∈ D.incidences \ P.interior, ∀ k : Fin 5,
    hexRegionClsInc G D e = k ↔
      hexFiniteStripCoreContourPart C k (D.mid e.vtx e.edge)
  taup : ℝ
  taum : ℝ
  tau_eq : taup + taum = C.tau
  phaseL : (∑ e ∈ (D.incidences \ P.interior).filter
        (fun e => hexRegionClsInc G D e = 1),
      D.obs (D.mid e.vtx e.edge)) =
    Complex.exp ((hexPhase_sideTilt O.headL : ℝ) * Complex.I)
      * ((hexBdryCl * C.lam : ℝ) : ℂ)
  phaseTp : (∑ e ∈ (D.incidences \ P.interior).filter
        (fun e => hexRegionClsInc G D e = 2),
      D.obs (D.mid e.vtx e.edge)) =
    Complex.exp ((hexPhase_sideTilt O.headTp : ℝ) * Complex.I)
      * ((hexBdryCt * taup : ℝ) : ℂ)
  phaseTm : (∑ e ∈ (D.incidences \ P.interior).filter
        (fun e => hexRegionClsInc G D e = 3),
      D.obs (D.mid e.vtx e.edge)) =
    Complex.exp ((hexPhase_sideTilt O.headTm : ℝ) * Complex.I)
      * ((hexBdryCt * taum : ℝ) : ℂ)
  phaseU : (∑ e ∈ (D.incidences \ P.interior).filter
        (fun e => hexRegionClsInc G D e = 4),
      D.obs (D.mid e.vtx e.edge)) =
    Complex.exp ((hexPhase_sideTilt O.headU : ℝ) * Complex.I)
      * ((C.ups : ℝ) : ℂ)

end StatMech.Universality
