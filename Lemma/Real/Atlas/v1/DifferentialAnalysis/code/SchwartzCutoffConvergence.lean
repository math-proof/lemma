module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.DifferentialAnalysis.code.SchwartzCutoffConvergence
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Filter Topology Metric SchwartzMap
open scoped NNReal


/--
[bumpSeq_rIn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {m : ℕ} :
-- imply
  (bumpSeq (E := E) m).rIn = ↑m + 1 :=
-- proof
  rfl

/--
[bumpSeq_rOut](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma bumpSeq_rOut
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {m : ℕ} :
-- imply
  (bumpSeq (E := E) m).rOut = ↑m + 2 :=
-- proof
  rfl

/--
[bumpSeq_one_of_norm_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma bumpSeq_one_of_norm_le
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {m : ℕ}
  {x : E}
-- given
  (h : ‖x‖ ≤ ↑m + 1) :
-- imply
  bumpSeq (E := E) m x = 1 := by
-- proof
  apply ContDiffBump.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact h

/--
[bumpSeq_hasTemperateGrowth](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma bumpSeq_hasTemperateGrowth
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {m : ℕ} :
-- imply
  Function.HasTemperateGrowth (fun x => (bumpSeq (E := E) m x : ℝ)) :=
-- proof
  HasCompactSupport.hasTemperateGrowth (bumpSeq m).hasCompactSupport (bumpSeq m).contDiff

/--
[bumpCutoffMul_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma bumpCutoffMul_apply
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F}
  {x : E} :
-- imply
  bumpCutoffMul m f x = bumpSeq (E := E) m x • f x := by
-- proof
  unfold bumpCutoffMul
  exact SchwartzMap.smulLeftCLM_apply_apply
    (bumpSeq_hasTemperateGrowth (m := m)) f x

/--
[bumpCutoffMul_hasCompactSupport](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma bumpCutoffMul_hasCompactSupport
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F} :
-- imply
  HasCompactSupport (bumpCutoffMul m f) := by
-- proof
  apply HasCompactSupport.of_support_subset_isCompact (K := Metric.closedBall 0 (↑m + 2))
    (isCompact_closedBall 0 _)
  intro x hx
  rw [Function.mem_support] at hx
  simp only [bumpCutoffMul_apply] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have hout : (bumpSeq (E := E) m).rOut ≤ dist x 0 := by
    rw [dist_zero_right]; simp only [bumpSeq]; linarith
  have := (bumpSeq m).zero_of_le_dist hout
  simp [this] at hx

/--
[sub_bumpCutoffMul_eventuallyEq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma sub_bumpCutoffMul_eventuallyEq_zero
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F}
  {x : E}
-- given
  (h : ‖x‖ < ↑m + 1) :
-- imply
  (fun y => (f - bumpCutoffMul m f) y) =ᶠ[nhds x] (fun _ => (0 : F)) := by
-- proof
  have hmem : x ∈ Metric.ball (0 : E) (bumpSeq (E := E) m).rIn := by
    simp only [Metric.mem_ball, dist_zero_right, bumpSeq]; exact h
  have hev := (bumpSeq (E := E) m).eventuallyEq_one_of_mem_ball hmem
  filter_upwards [hev] with y hy
  change f y - bumpCutoffMul m f y = 0
  rw [bumpCutoffMul_apply, hy]
  simp only [Pi.one_apply, one_smul, sub_self]

/--
[iteratedFDeriv_sub_bumpCutoffMul_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma iteratedFDeriv_sub_bumpCutoffMul_eq_zero
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m n : ℕ}
  {f : SchwartzMap E F}
  {x : E}
-- given
  (h : ‖x‖ < ↑m + 1) :
-- imply
  iteratedFDeriv ℝ n (fun y => (f - bumpCutoffMul m f) y) x = 0 := by
-- proof
  have hev := sub_bumpCutoffMul_eventuallyEq_zero (m := m) (f := f) h
  have h := (hev.iteratedFDeriv ℝ n).eq_of_nhds
  rw [h]
  obtain rfl | hn := eq_or_ne n 0
  ·
    ext v
    simp
  · simp [iteratedFDeriv_const_of_ne hn (0 : F)]

/--
[SchwartzMap.seminorm_le_div_of_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzCutoffConvergence.lean)
-/
@[path]
private lemma seminorm_le_div_of_vanish
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  [NormedField 𝕜]
  [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]
  {g : SchwartzMap E F}
  {k j : ℕ}
  {R : ℝ}
-- given
  (h₀ : R > 0)
  (h₁ : ∀ x : E, ‖x‖ < R → iteratedFDeriv ℝ j (⇑g) x = 0) :
-- imply
  (SchwartzMap.seminorm 𝕜 k j) g ≤ (SchwartzMap.seminorm 𝕜 (k + 1) j) g / R := by
-- proof
  rw [div_eq_inv_mul]
  apply g.seminorm_le_bound 𝕜 k j (by positivity)
  intro x
  if hx : ‖x‖ < R then
    rw [h₁ x hx, norm_zero, mul_zero]
    positivity
  else
    push Not at hx
    have h_eq₁ : ‖x‖ ^ k * ‖iteratedFDeriv ℝ j (⇑g) x‖ =
        R⁻¹ * (R * ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j (⇑g) x‖ := by
      rw [inv_mul_cancel_left₀ (ne_of_gt h₀)]
    have h_le₁ : R⁻¹ * (R * ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j (⇑g) x‖ ≤
        R⁻¹ * (‖x‖ * ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j (⇑g) x‖ := by
      gcongr
    have h_eq₂ : R⁻¹ * (‖x‖ * ‖x‖ ^ k) * ‖iteratedFDeriv ℝ j (⇑g) x‖ =
        R⁻¹ * (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ j (⇑g) x‖) := by
      rw [pow_succ]
      ring
    refine h_eq₁.le.trans (h_le₁.trans (h_eq₂.le.trans ?_))
    gcongr
    exact SchwartzMap.le_seminorm 𝕜 (k + 1) j g x

public abbrev SchwartzMap.bumpSeq_rIn
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {m : ℕ} :
  (bumpSeq (E := E) m).rIn = ↑m + 1 :=
  main (E := E) (m := m)

public abbrev SchwartzMap.bumpSeq_rOut
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {m : ℕ} :
  (bumpSeq (E := E) m).rOut = ↑m + 2 :=
  _root_.bumpSeq_rOut (E := E) (m := m)

public abbrev SchwartzMap.bumpSeq_one_of_norm_le
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {m : ℕ}
  {x : E}
  (hx : ‖x‖ ≤ ↑m + 1) :
  bumpSeq (E := E) m x = 1 :=
  _root_.bumpSeq_one_of_norm_le (m := m) (x := x) hx

public abbrev SchwartzMap.bumpSeq_hasTemperateGrowth
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {m : ℕ} :
  Function.HasTemperateGrowth (fun x => (bumpSeq (E := E) m x : ℝ)) :=
  _root_.bumpSeq_hasTemperateGrowth (m := m)

public abbrev SchwartzMap.bumpCutoffMul_apply
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F}
  {x : E} :
  bumpCutoffMul m f x = bumpSeq (E := E) m x • f x :=
  _root_.bumpCutoffMul_apply (m := m) (f := f) (x := x)

public abbrev SchwartzMap.bumpCutoffMul_hasCompactSupport
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F} :
  HasCompactSupport (bumpCutoffMul m f) :=
  _root_.bumpCutoffMul_hasCompactSupport (m := m) (f := f)

public abbrev SchwartzMap.sub_bumpCutoffMul_eventuallyEq_zero
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F}
  {x : E}
  (hx : ‖x‖ < ↑m + 1) :
  (fun y => (f - bumpCutoffMul m f) y) =ᶠ[nhds x] (fun _ => (0 : F)) :=
  _root_.sub_bumpCutoffMul_eventuallyEq_zero (m := m) (f := f) (x := x) hx

public abbrev SchwartzMap.iteratedFDeriv_sub_bumpCutoffMul_eq_zero
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {m : ℕ}
  {f : SchwartzMap E F}
  {n : ℕ}
  {x : E}
  (hx : ‖x‖ < ↑m + 1) :
  iteratedFDeriv ℝ n (fun y => (f - bumpCutoffMul m f) y) x = 0 :=
  _root_.iteratedFDeriv_sub_bumpCutoffMul_eq_zero (m := m) (f := f) (n := n) (x := x) hx

set_option linter.overlappingInstances false in
public abbrev SchwartzMap.seminorm_le_div_of_vanish
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [NormedAddCommGroup F]
  [NormedSpace ℝ F]
  {𝕜 : Type*}
  [NormedField 𝕜]
  [NormedSpace 𝕜 F]
  [SMulCommClass ℝ 𝕜 F]
  {g : SchwartzMap E F}
  {k j : ℕ}
  {R : ℝ}
  (hR : 0 < R)
  (hvanish : ∀ x : E, ‖x‖ < R → iteratedFDeriv ℝ j (⇑g) x = 0) :
  (SchwartzMap.seminorm 𝕜 k j) g ≤ (SchwartzMap.seminorm 𝕜 (k + 1) j) g / R :=
  _root_.seminorm_le_div_of_vanish (𝕜 := 𝕜) (g := g) (k := k) (j := j) (R := R) hR hvanish


-- created on 2026-10-23
-- updated on 2026-12-17
