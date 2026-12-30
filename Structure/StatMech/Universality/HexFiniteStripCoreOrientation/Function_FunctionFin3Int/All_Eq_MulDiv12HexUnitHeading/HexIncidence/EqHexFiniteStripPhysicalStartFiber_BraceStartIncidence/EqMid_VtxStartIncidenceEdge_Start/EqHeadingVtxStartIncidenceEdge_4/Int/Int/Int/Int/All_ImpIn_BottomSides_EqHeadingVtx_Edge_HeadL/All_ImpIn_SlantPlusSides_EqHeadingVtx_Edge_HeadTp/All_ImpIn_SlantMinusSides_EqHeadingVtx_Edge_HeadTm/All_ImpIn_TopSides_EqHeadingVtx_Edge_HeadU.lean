/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexSmallIncidenceEnumeration.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Theorem.StatisticalMechanics.Code.Universality.HexSmallIncidenceEnumeration.Part3
@[expose] public section


namespace StatMech.Universality

open Complex HexWalk Set
open scoped BigOperators
structure HexFiniteStripCoreOrientation
    {V : Type*} [DecidableEq V]
    {R : HexFiniteRegion} {h0 : ℤ} {D : HexDomain V}
    {P : D.InteriorPairing}
    (C : HexFiniteStripBoundaryCore R h0 D P) where
  heading : V → Fin 3 → ℤ
  hgeom : ∀ v j,
    D.mid v j - D.pos v = (1 / 2 : ℂ) * hexUnit (heading v j)
  startIncidence : HexIncidence V
  startFiber_singleton :
    hexFiniteStripPhysicalStartFiber (R := R) P = {startIncidence}
  start_mid : D.mid startIncidence.vtx startIncidence.edge = R.start
  start_heading : heading startIncidence.vtx startIncidence.edge = 4
  headL : ℤ
  headTp : ℤ
  headTm : ℤ
  headU : ℤ
  hHeadL : ∀ e ∈ D.incidences \ P.interior,
    D.mid e.vtx e.edge ∈ C.sides.bottom →
      heading e.vtx e.edge = headL
  hHeadTp : ∀ e ∈ D.incidences \ P.interior,
    D.mid e.vtx e.edge ∈ C.sides.slantPlus →
      heading e.vtx e.edge = headTp
  hHeadTm : ∀ e ∈ D.incidences \ P.interior,
    D.mid e.vtx e.edge ∈ C.sides.slantMinus →
      heading e.vtx e.edge = headTm
  hHeadU : ∀ e ∈ D.incidences \ P.interior,
    D.mid e.vtx e.edge ∈ C.sides.top →
      heading e.vtx e.edge = headU

end StatMech.Universality
