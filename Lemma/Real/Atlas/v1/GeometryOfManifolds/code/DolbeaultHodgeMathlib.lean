module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Def.v1.Atlas.GeometryOfManifolds.code.DolbeaultHodgeMathlib.Part2
public import Structure.DolbeaultHodgeMathlib.DolbeaultData.All_FunctionDiffFormS.All_FunctionDiffFormS.All_FunctionDiffFormS_Add_1.All_EqDelbarDelbar_0.All_EqDelbar_AddDelbarS.All_EqDelbar_SMul_Delbar.All_EqBox_bar_AddDelbarDelbar_star_Delbar_starDelbar.All_EqDelbar_star_AddDelbar_starS.All_EqDelbar_star_SMul_Delbar_star
public import Structure.DolbeaultHodgeMathlib.HasDelbarAdjoint.All_EqInnerSIp
open ContinuousAlternatingMap DolbeaultHodgeMathlib


public abbrev DolbeaultHodgeMathlib.L2InnerProduct.inner_eq_mathlibInner
  {n : ℕ}
  {i : L2InnerProduct n}
  {k : ℕ}
  {α β : DiffForm n k} :
-- imply
  i.inner α β = @Inner.inner ℝ (DiffForm n k) (i.toInnerProductSpace k).toInner α β := by
-- proof
  rfl

public abbrev DolbeaultHodgeMathlib.harmonic_is_delbar_closed
  {n : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
  {k : ℕ}
-- given
  (q : HasDelbarAdjoint i d)
  (h : DiffForm n (k + 1))
  (z : d.box_bar h = 0) :
-- imply
  d.delbar h = 0 := by
-- proof
  have hzero : i.inner (d.box_bar h) h = 0 := by
    rw [z]
    have : (0 : DiffForm n (k + 1)) = (0 : ℝ) • h := by simp [zero_smul]
    rw [this, i.inner_smul_left]; ring
  rw [d.box_bar_eq, i.inner_add_left] at hzero
  have e1 := q.adj (d.delbar_star h) h
  have e2 : i.inner (d.delbar_star (d.delbar h)) h =
    i.inner (d.delbar h) (d.delbar h) := by
    rw [i.inner_symm]; exact (q.adj h (d.delbar h)).symm
  rw [e1, e2] at hzero
  have n1 : (0 : ℝ) ≤ i.inner (d.delbar_star h) (d.delbar_star h) :=
    i.inner_self_nonneg _
  have n2 : (0 : ℝ) ≤ i.inner (d.delbar h) (d.delbar h) := i.inner_self_nonneg _
  exact i.inner_self_eq_zero _ (by linarith)

public abbrev DolbeaultHodgeMathlib.harmonic_is_delbar_star_zero
  {n : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
  {k : ℕ}
-- given
  (q : HasDelbarAdjoint i d)
  (h : DiffForm n (k + 1))
  (z : d.box_bar h = 0) :
-- imply
  d.delbar_star h = 0 := by
-- proof
  have hzero : i.inner (d.box_bar h) h = 0 := by
    rw [z]
    have : (0 : DiffForm n (k + 1)) = (0 : ℝ) • h := by simp [zero_smul]
    rw [this, i.inner_smul_left]; ring
  rw [d.box_bar_eq, i.inner_add_left] at hzero
  have e1 := q.adj (d.delbar_star h) h
  have e2 : i.inner (d.delbar_star (d.delbar h)) h =
    i.inner (d.delbar h) (d.delbar h) := by
    rw [i.inner_symm]; exact (q.adj h (d.delbar h)).symm
  rw [e1, e2] at hzero
  have n1 : (0 : ℝ) ≤ i.inner (d.delbar_star h) (d.delbar_star h) :=
    i.inner_self_nonneg _
  have n2 : (0 : ℝ) ≤ i.inner (d.delbar h) (d.delbar h) := i.inner_self_nonneg _
  exact i.inner_self_eq_zero _ (by linarith)

public abbrev DolbeaultHodgeMathlib.box_bar_harmonic_unique
  {n : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
  {k : ℕ}
  {a b : DiffForm n k}
-- given
  (q : HasDelbarAdjoint i d)
  (h₀ h₁ : DiffForm n (k + 1))
  (z₁ : d.box_bar h₀ = 0)
  (z₂ : d.box_bar h₁ = 0)
  (c : h₀ + d.delbar a = h₁ + d.delbar b) :
-- imply
  h₀ = h₁ := by
-- proof
  have hstar1 := harmonic_is_delbar_star_zero (i := i) (d := d) q h₀ z₁
  have hstar2 := harmonic_is_delbar_star_zero (i := i) (d := d) q h₁ z₂
  have hdiff : h₀ - h₁ = d.delbar b - d.delbar a := by
    have h1 : h₀ - h₁ = h₀ + d.delbar a - (h₁ + d.delbar a) := by abel
    have h2 : d.delbar b - d.delbar a = h₁ + d.delbar b - (h₁ + d.delbar a) := by abel
    rw [h1, h2, c]
  have hdelbar_sub : d.delbar b - d.delbar a = d.delbar (b + (-1 : ℝ) • a) := by
    rw [d.delbar_add, d.delbar_smul]; simp [sub_eq_add_neg]
  have hsub_eq : h₀ - h₁ = h₀ + (-1 : ℝ) • h₁ := by simp [sub_eq_add_neg]
  have hstar_diff : d.delbar_star (h₀ - h₁) = 0 := by
    rw [hsub_eq, d.delbar_star_add, d.delbar_star_smul, hstar1, hstar2, smul_zero, add_zero]
  have hstar_delbar : d.delbar_star (d.delbar (b + (-1 : ℝ) • a)) = 0 := by
    rwa [← hdelbar_sub, ← hdiff]
  suffices hinner_zero : i.inner (h₀ - h₁) (h₀ - h₁) = 0 from
    sub_eq_zero.mp (i.inner_self_eq_zero _ hinner_zero)
  conv_lhs => rw [hdiff, hdelbar_sub]
  rw [i.inner_symm, q.adj, hstar_delbar, i.inner_symm]
  have : (0 : DiffForm n k) = (0 : ℝ) • (b + (-1 : ℝ) • a) := by simp [zero_smul]
  rw [this, i.inner_smul_left]; ring
-- Existence in Hodge–Dolbeault decomposition: every $\bar\partial$-closed form $\alpha$ has
-- a decomposition $\alpha = h + \bar\partial \beta$ with $h$ harmonic ($\bar\square h = 0$).

/--
[L2InnerProduct.inner_eq_mathlibInner](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DolbeaultHodgeMathlib.lean)
-/
@[path]
private lemma main
  {n k : ℕ}
  {i : L2InnerProduct n}
  {α β : DiffForm n k} :
-- imply
  i.inner α β = @Inner.inner ℝ (DiffForm n k) (i.toInnerProductSpace k).toInner α β :=
-- proof
  DolbeaultHodgeMathlib.L2InnerProduct.inner_eq_mathlibInner (i := i) (α := α) (β := β)

/--
[harmonic_is_delbar_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DolbeaultHodgeMathlib.lean)
-/
@[path]
private lemma harmonic_is_delbar_closed_path
  {n k : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
-- given
  (q : HasDelbarAdjoint i d)
  (h : DiffForm n (k + 1))
  (z : d.box_bar h = 0) :
-- imply
  d.delbar h = 0 :=
-- proof
  DolbeaultHodgeMathlib.harmonic_is_delbar_closed (i := i) (d := d) q h z

/--
[harmonic_is_delbar_star_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DolbeaultHodgeMathlib.lean)
-/
@[path]
private lemma harmonic_is_delbar_star_zero_path
  {n k : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
-- given
  (q : HasDelbarAdjoint i d)
  (h : DiffForm n (k + 1))
  (z : d.box_bar h = 0) :
-- imply
  d.delbar_star h = 0 :=
-- proof
  DolbeaultHodgeMathlib.harmonic_is_delbar_star_zero (i := i) (d := d) q h z

/--
[box_bar_harmonic_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/DolbeaultHodgeMathlib.lean)
-/
@[path]
private lemma box_bar_harmonic_unique_path
  {n k : ℕ}
  {i : L2InnerProduct n}
  {d : DolbeaultData n}
  {a b : DiffForm n k}
-- given
  (q : HasDelbarAdjoint i d)
  (h₀ h₁ : DiffForm n (k + 1))
  (z₁ : d.box_bar h₀ = 0)
  (z₂ : d.box_bar h₁ = 0)
  (c : h₀ + d.delbar a = h₁ + d.delbar b) :
-- imply
  h₀ = h₁ :=
-- proof
  DolbeaultHodgeMathlib.box_bar_harmonic_unique (i := i) (d := d) (a := a) (b := b) q h₀ h₁ z₁ z₂ c


-- created on 2026-10-23
-- updated on 2026-12-15
