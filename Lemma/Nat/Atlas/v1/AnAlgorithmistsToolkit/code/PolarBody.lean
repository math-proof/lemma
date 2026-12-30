module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.PolarBody
open RealInnerProductSpace ConvexGeometry
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[subset_polarBody_polarBody](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/PolarBody.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {K : Set E} :
-- imply
  K ⊆ polarBody (polarBody K) := by
-- proof
  intro x hx y hy
  rw [real_inner_comm]
  exact hy x hx


/--
[subset_polarBody_polarBody](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/PolarBody.lean)
-/
public abbrev ConvexGeometry.subset_polarBody_polarBody := @_root_.main



/--
[polarBody_polarBody_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/PolarBody.lean)
-/
@[path]
private lemma polarBody_polarBody_eq_path
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  [CompleteSpace E]
  {K : Set E}
-- given
  (hK_convex : Convex ℝ K)
  (hK_closed : IsClosed K)
  (hK_zero : (0 : E) ∈ K) :
-- imply
  polarBody (polarBody K) = K := by
-- proof
  refine Set.Subset.antisymm ?_ (main (K := K))
  intro y hy
  by_contra h
  obtain ⟨f, u, hfK, hfy⟩ := geometric_hahn_banach_closed_point hK_convex hK_closed h
  have hu_pos : 0 < u := by
    have := hfK 0 hK_zero
    simp at this
    exact this
  set v := (InnerProductSpace.toDual ℝ E).symm f
  have hfv : ∀ x : E, f x = @inner ℝ E _ v x := by
    intro x
    have heq : f = (InnerProductSpace.toDual ℝ E) v :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
    rw [heq, InnerProductSpace.toDual_apply_apply]
  have hvu_mem : (u⁻¹ • v) ∈ polarBody K := by
    intro x hx
    rw [inner_smul_left, RCLike.conj_to_real, ← hfv]
    rw [inv_mul_le_iff₀ hu_pos]
    linarith [hfK x hx]
  have hvu_y : @inner ℝ E _ (u⁻¹ • v) y > 1 := by
    rw [inner_smul_left, RCLike.conj_to_real, ← hfv]
    rw [show (u⁻¹ * f y > 1) ↔ (1 < u⁻¹ * f y) from gt_iff_lt]
    rw [one_lt_inv_mul₀ hu_pos]
    linarith
  have hcontra := hy (u⁻¹ • v) hvu_mem
  have := real_inner_comm (u⁻¹ • v) y
  linarith


-- created on 2026-10-23
-- updated on 2026-12-30