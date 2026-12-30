module
import all Def.StatisticalMechanics.Code.Universality.HexInfraDisplacement.Part3
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexLattice.Part11
public import Theorem.StatisticalMechanics.Code.Universality.HexWall3.Part4
public import Def.StatisticalMechanics.Code.Universality.HexInfraDisplacement.Part3
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexInfraDisplacement.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open HexWalk List
open Complex (I)

open scoped BigOperators Real


@[simp]
theorem hexInfra_stepReSum_nil (h : ℤ) : hexInfra_stepReSum h [] = 0 := by rfl

@[simp]
theorem hexInfra_stepReSum_cons (h t : ℤ) (l : List ℤ) :
  hexInfra_stepReSum h (t :: l) =
    (HexWalk.halfStep h).re + (HexWalk.halfStep (h + t)).re + hexInfra_stepReSum (h + t) l := by
  rfl


theorem hexInfra_midAccum_re (m : ℂ) (h : ℤ) (l : List ℤ) :
  (hexInfra_midAccum m h l).re = m.re + hexInfra_stepReSum h l := by
  induction l generalizing m h with
  | nil => simp
  | cons t l ih =>
    rw [hexInfra_midAccum_cons, ih, hexInfra_stepReSum_cons]
    simp only [Complex.add_re]
    ring


theorem hexInfra_ofTurns_last_re (a : ℂ) (h₀ : ℤ) (l : List ℤ) :
  (hexInfra_midAccum a h₀ l + HexWalk.halfStep (hexInfra_headAccum h₀ l)).re =
    a.re + hexInfra_stepReSum h₀ l + (HexWalk.halfStep (hexInfra_headAccum h₀ l)).re := by
  rw [Complex.add_re, hexInfra_midAccum_re]


theorem hexInfra_halfStep_re_abs_le (h : ℤ) : |(HexWalk.halfStep h).re| ≤ 1 / 2 := by
  have hre : (HexWalk.halfStep h).re =
    1 / 2 * (π / 6 + (h : ℝ) * (π / 3)).cos := by
    unfold HexWalk.halfStep hexUnit
    rw [show (I * ((π : ℂ) / 6 + ((h : ℝ) : ℂ) * ((π : ℂ) / 3))) =
      ((π / 6 + (h : ℝ) * (π / 3) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    norm_num
  rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [Real.abs_cos_le_one (π / 6 + (h : ℝ) * (π / 3))]


theorem hexInfra_halfStep_re_le (h : ℤ) : (HexWalk.halfStep h).re ≤ 1 / 2 :=
  (abs_le.mp (hexInfra_halfStep_re_abs_le h)).2


theorem hexInfra_stepReSum_le_length (h : ℤ) (l : List ℤ) :
  hexInfra_stepReSum h l ≤ l.length := by
  induction l generalizing h with
  | nil => simp
  | cons t l ih =>
    rw [hexInfra_stepReSum_cons, List.length_cons]
    have h1 := hexInfra_halfStep_re_le h
    have h2 := hexInfra_halfStep_re_le (h + t)
    have hih := ih (h + t)
    push_cast
    linarith


theorem hexInfra_verticesAux_last_re_le (m : ℂ) (h : ℤ) (l : List ℤ) :
  (hexInfra_midAccum m h l + HexWalk.halfStep (hexInfra_headAccum h l)).re
    ≤ m.re + (l.length + 1) := by
  rw [Complex.add_re, hexInfra_midAccum_re]
  have h1 := hexInfra_stepReSum_le_length h l
  have h2 := hexInfra_halfStep_re_le (hexInfra_headAccum h l)
  linarith


end StatMech.Universality
