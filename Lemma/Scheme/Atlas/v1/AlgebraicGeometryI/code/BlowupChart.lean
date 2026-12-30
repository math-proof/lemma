module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.BlowupChart
open Polynomial
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[blowupChartMap_eq_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
@[path]
private lemma main
  {k : Type*}
  [CommRing k]
  {p : Polynomial (Polynomial k)} :
-- imply
  blowupChartMap k p = p.comp (C X * X) := by
-- proof
  simp [blowupChartMap, comp]


/--
[blowupChartMap_eq_comp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
public abbrev blowupChartMap_eq_comp := @_root_.main

/--
[blowupChartMap_X](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
@[path]
private lemma blowupChartMap_X_path
  {k : Type*}
  [CommRing k] :
-- imply
  blowupChartMap k X = C (X : Polynomial k) * X := by
-- proof
  simp [blowupChartMap]


/--
[blowupChartMap_X](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
public abbrev blowupChartMap_X := @_root_.blowupChartMap_X_path

/--
[blowupChartMap_C](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
@[path]
private lemma blowupChartMap_C_path
  {k : Type*}
  [CommRing k]
  {a : Polynomial k} :
-- imply
  blowupChartMap k (C a) = C a := by
-- proof
  simp [blowupChartMap]


/--
[blowupChartMap_C](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
public abbrev blowupChartMap_C := @_root_.blowupChartMap_C_path

/--
[blowupChartMap_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BlowupChart.lean)
-/
@[path]
private lemma blowupChartMap_injective_path
  {k : Type*}
  [CommRing k]
  [IsDomain k] :
-- imply
  Function.Injective (blowupChartMap k) := by
-- proof
  intro p q hpq
  rw [← sub_eq_zero]
  have h : blowupChartMap k (p - q) = 0 := by rw [map_sub, sub_eq_zero, hpq]
  rw [main] at h
  rw [comp_eq_zero_iff] at h
  obtain h1 | ⟨_, hq⟩ := h
  · exact h1
  · exfalso
    have h0 : (C (X : Polynomial k) * X : Polynomial (Polynomial k)).coeff 0 = 0 := by
      simp [coeff_mul]
    rw [h0, map_zero] at hq
    have : (C (X : Polynomial k) * X : Polynomial (Polynomial k)) ≠ 0 := by
      intro h0
      have := congr_arg (fun p => coeff p 1) h0
      simp at this
    exact this hq


-- created on 2026-10-23
-- updated on 2026-12-30