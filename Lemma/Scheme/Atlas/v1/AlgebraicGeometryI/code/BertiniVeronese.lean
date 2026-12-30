module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.BertiniVeronese.Part3
open MvPolynomial Finset sets where a specified monomial coefficient is nonzero. -/ BertiniVeronese
open sets where a specified monomial coefficient is nonzero. -/
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[veroneseMonomialCount_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma main
  {n d : ℕ} :
-- imply
  0 < veroneseMonomialCount n d :=
-- proof
  Nat.choose_pos (Nat.le_add_left d n)


/--
[veroneseMonomialCount_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.veroneseMonomialCount_pos := @_root_.main


/--
[choose_two_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma choose_two_ge_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  n + 2 ≤ Nat.choose (n + 2) 2 := by
-- proof
  rw [Nat.choose_two_right]
  have h1 : n + 2 - 1 = n + 1 := by omega
  rw [h1]
  have h2 : 2 ≤ n + 1 := by omega
  have h3 : (n + 2) * 2 ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_left (n + 2) h2
  have h4 : (n + 2) * 2 / 2 ≤ (n + 2) * (n + 1) / 2 := Nat.div_le_div_right h3
  simp at h4
  exact h4


/--
[choose_two_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.choose_two_ge := @_root_.choose_two_ge_path


/--
[choose_add_ge_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma choose_add_ge_succ_path
  {n d : ℕ}
-- given
  (hd : 1 ≤ d) :
-- imply
  n + 1 ≤ Nat.choose (n + d) d := by
-- proof
  have hsym : Nat.choose (n + d) n = Nat.choose (n + d) d := by
    have h := Nat.choose_symm (show n ≤ n + d by omega)
    have hnd : n + d - n = d := by omega
    rwa [hnd] at h
  rw [← hsym]
  have h1 : Nat.choose (n + 1) n ≤ Nat.choose (n + d) n :=
    Nat.choose_le_choose n (by omega)
  have h2 : Nat.choose (n + 1) n = n + 1 := by
    have h := Nat.choose_symm (show n ≤ n + 1 by omega)
    have hnn : n + 1 - n = 1 := by omega
    rw [hnn] at h
    rw [← h, Nat.choose_one_right]
  omega


/--
[choose_add_ge_succ](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.choose_add_ge_succ := @_root_.choose_add_ge_succ_path


/--
[choose_add_ge_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma choose_add_ge_add_two_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  n + 2 ≤ Nat.choose (n + d) d := by
-- proof
  have hsym : Nat.choose (n + d) n = Nat.choose (n + d) d := by
    have h := Nat.choose_symm (show n ≤ n + d by omega)
    have hnd : n + d - n = d := by omega
    rwa [hnd] at h
  rw [← hsym]
  have h1 : Nat.choose (n + 2) n ≤ Nat.choose (n + d) n :=
    Nat.choose_le_choose n (by omega)
  have h2 : Nat.choose (n + 2) n = Nat.choose (n + 2) 2 := by
    have h := Nat.choose_symm (show n ≤ n + 2 by omega)
    have hnn : n + 2 - n = 2 := by omega
    rwa [hnn] at h
  have h3 := choose_two_ge_path n hn
  omega


/--
[choose_add_ge_add_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.choose_add_ge_add_two := @_root_.choose_add_ge_add_two_path


/--
[veroneseEmbedDim_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma veroneseEmbedDim_ge_path
  {n d : ℕ}
-- given
  (hd : 1 ≤ d) :
-- imply
  n ≤ veroneseEmbedDim n d := by
-- proof
  unfold veroneseEmbedDim
  have := choose_add_ge_succ_path n d hd
  omega


/--
[veroneseEmbedDim_ge](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.veroneseEmbedDim_ge := @_root_.veroneseEmbedDim_ge_path


/--
[veronese_hypersurface_is_hyperplane](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma veronese_hypersurface_is_hyperplane_path
  {n d : ℕ} :
-- imply
  hypersurfaceParamDim n d = veroneseEmbedDim n d :=
-- proof
  rfl


/--
[veronese_hypersurface_is_hyperplane](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.veronese_hypersurface_is_hyperplane := @_root_.veronese_hypersurface_is_hyperplane_path


/--
[bertini_veronese_dimension_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma bertini_veronese_dimension_count_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  smoothnessConditionCount n ≤ hypersurfaceParamDim n d := by
-- proof
  unfold smoothnessConditionCount hypersurfaceParamDim
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[bertini_veronese_dimension_count](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.bertini_veronese_dimension_count := @_root_.bertini_veronese_dimension_count_path


/--
[incidence_variety_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma incidence_variety_dim_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  n + (hypersurfaceParamDim n d - smoothnessConditionCount n) < veroneseMonomialCount n d := by
-- proof
  unfold hypersurfaceParamDim smoothnessConditionCount veroneseMonomialCount
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[incidence_variety_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.incidence_variety_dim := @_root_.incidence_variety_dim_path


/--
[generic_hypersurface_smooth_codim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma generic_hypersurface_smooth_codim_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  n + (hypersurfaceParamDim n d - smoothnessConditionCount n) + 1 ≤ hypersurfaceParamDim n d := by
-- proof
  unfold hypersurfaceParamDim smoothnessConditionCount
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[generic_hypersurface_smooth_codim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.generic_hypersurface_smooth_codim := @_root_.generic_hypersurface_smooth_codim_path


/--
[discriminant_codimension_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma discriminant_codimension_pos_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  1 ≤ hypersurfaceParamDim n d - (n + (hypersurfaceParamDim n d - smoothnessConditionCount n)) := by
-- proof
  unfold hypersurfaceParamDim smoothnessConditionCount
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[discriminant_codimension_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.discriminant_codimension_pos := @_root_.discriminant_codimension_pos_path


/--
[generic_section_smooth_codim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma generic_section_smooth_codim_path
  {n d k : ℕ}
-- given
  (hd : 2 ≤ d)
  (hk : k ≤ n)
  (hn : 1 ≤ n) :
-- imply
  k + (hypersurfaceParamDim n d - (k + 1)) + 1 ≤ hypersurfaceParamDim n d := by
-- proof
  unfold hypersurfaceParamDim
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[generic_section_smooth_codim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.generic_section_smooth_codim := @_root_.generic_section_smooth_codim_path


/--
[veronese_bertini_summary](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma veronese_bertini_summary_path
  {n d : ℕ}
-- given
  (hd : 2 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  n + (Nat.choose (n + d) d - 1 - (n + 1)) < Nat.choose (n + d) d - 1 ∧ Nat.choose (n + d) d - 1 = veroneseEmbedDim n d ∧ n + 1 ≤ Nat.choose (n + d) d := by
-- proof
  refine ⟨?_, rfl, choose_add_ge_succ_path n d (by omega)⟩
  have := choose_add_ge_add_two_path n d hd hn
  omega


/--
[veronese_bertini_summary](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev BertiniVeronese.veronese_bertini_summary := @_root_.veronese_bertini_summary_path


/--
[smooth_hypersurface_implies_smooth_intersection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma smooth_hypersurface_implies_smooth_intersection_path
  {k : Type}
  [Field k]
  {n : ℕ}
  {f : MvPolynomial (Fin (n + 1)) k}
  {X : SmoothProjectiveVariety k n}
-- given
  (hf : IsSmooth_hypersurface f) :
-- imply
  IsSmooth_intersection_variety f X := by
-- proof
  intro x hx_ne _ hx_vanish
  by_contra h_all_vanish
  push Not at h_all_vanish
  exact absurd hx_vanish (hf x hx_ne h_all_vanish)


/--
[smooth_hypersurface_implies_smooth_intersection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
public abbrev smooth_hypersurface_implies_smooth_intersection := @_root_.smooth_hypersurface_implies_smooth_intersection_path

/--
[veroneseMonomialCount_ge_two_for_bertini](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/BertiniVeronese.lean)
-/
@[path]
private lemma veroneseMonomialCount_ge_two_for_bertini_path
  {n d : ℕ}
-- given
  (hd : 1 ≤ d)
  (hn : 1 ≤ n) :
-- imply
  2 ≤ BertiniVeronese.veroneseMonomialCount n d := by
-- proof
  unfold BertiniVeronese.veroneseMonomialCount
  have : n + 1 ≤ Nat.choose (n + d) d := choose_add_ge_succ_path n d hd
  omega
/-- Corollary 28 (a), Lec 22: over an algebraically closed field, the generic degree-`d`
hypersurface in `ℙⁿ` is smooth, for any `d ≥ 1` and `n ≥ 1`. -/


-- created on 2026-10-23
-- updated on 2026-12-30