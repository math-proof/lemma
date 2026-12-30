module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Topology.MetricSpace.HausdorffDimensionFunction
open scoped NNReal Topology
open Filter
open HausdorffDimensionFunction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma main
  {ψ₁ ψ₂ : HausdorffDimensionFunction}
-- given
  (h : ∀ x, ψ₁ x = ψ₂ x) :
-- imply
  ψ₁ = ψ₂ :=
-- proof
  DFunLike.ext ψ₁ ψ₂ h


/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev HausdorffDimensionFunction.ext := @_root_.main


/--
[continuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma continuous_path
  {ψ : HausdorffDimensionFunction} :
-- imply
  Continuous (ψ : NNReal → NNReal) :=
-- proof
  ψ.toContinuousOrderHom.continuous_toFun


/--
[continuous](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev continuous := @_root_.continuous_path


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma monotone_path
  {ψ : HausdorffDimensionFunction} :
-- imply
  Monotone (ψ : NNReal → NNReal) :=
-- proof
  ψ.toContinuousOrderHom.monotone


/--
[monotone](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev HausdorffDimensionFunction.monotone := @_root_.monotone_path


/--
[map_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma map_zero_path
  {ψ : HausdorffDimensionFunction} :
-- imply
  ψ (0 : NNReal) = 0 :=
-- proof
  ψ.map_zero'


/--
[map_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev HausdorffDimensionFunction.map_zero := @_root_.map_zero_path


/--
[map_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma map_pos_path
  {ψ : HausdorffDimensionFunction}
  {r : NNReal}
-- given
  (hr : 0 < r) :
-- imply
  0 < ψ r :=
-- proof
  ψ.map_pos' hr


/--
[map_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev HausdorffDimensionFunction.map_pos := @_root_.map_pos_path


/--
[map_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma map_eq_zero_iff_path
  {ψ : HausdorffDimensionFunction}
  {r : NNReal} :
-- imply
  ψ r = 0 ↔ r = 0 := by
-- proof
  constructor
  · intro h
    by_contra hr
    have hrpos : 0 < r := pos_iff_ne_zero.mpr hr
    have hpos : 0 < ψ r := ψ.map_pos hrpos
    exact ne_of_gt hpos h
  · rintro rfl
    exact ψ.map_zero


/--
[map_eq_zero_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
public abbrev HausdorffDimensionFunction.map_eq_zero_iff := @_root_.map_eq_zero_iff_path


/--
[tendsto_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/MetricSpace/HausdorffDimensionFunction.lean)
-/
@[path]
private lemma tendsto_zero_path
  {ψ : HausdorffDimensionFunction} :
-- imply
  Tendsto (ψ : NNReal → NNReal) (𝓝[>] (0 : NNReal)) (𝓝 0) := by
-- proof
  have h : Tendsto (ψ : NNReal → NNReal) (𝓝 (0 : NNReal)) (𝓝 (ψ (0 : NNReal))) :=
    ψ.continuous.continuousAt
  rw [ψ.map_zero] at h
  exact h.mono_left inf_le_left


-- created on 2026-10-20
-- updated on 2026-12-30