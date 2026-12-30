module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.GBSplittingExistence.Part2
open BigOperators GBExistence
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[h1_dim_of_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma main
  {d : ℤ}
-- given
  (hd : 0 ≤ d) :
-- imply
  h1_dim d = 0 := by
-- proof
  unfold h1_dim; rw [Int.toNat_eq_zero]; omega


/--
[h1_dim_of_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h1_dim_of_nonneg := @_root_.main


/--
[h0_dim_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_dim_neg_path
  {d : ℤ}
-- given
  (hd : d < -1) :
-- imply
  h0_dim d = 0 := by
-- proof
  unfold h0_dim; rw [Int.toNat_eq_zero]; omega


/--
[h0_dim_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_dim_neg := @_root_.h0_dim_neg_path


/--
[h0_dim_nonpos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_dim_nonpos_path
  {d : ℤ}
-- given
  (hd : d ≤ -1) :
-- imply
  h0_dim d = 0 := by
-- proof
  unfold h0_dim; rw [Int.toNat_eq_zero]; omega


/--
[h0_dim_nonpos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_dim_nonpos := @_root_.h0_dim_nonpos_path


/--
[h0_dim_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_dim_pos_path
  {d : ℤ}
-- given
  (hd : 0 ≤ d) :
-- imply
  0 < h0_dim d := by
-- proof
  unfold h0_dim
  have : (d + 1).toNat ≠ 0 := by
    intro h; have := Int.toNat_eq_zero.mp h; omega
  omega


/--
[h0_dim_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_dim_pos := @_root_.h0_dim_pos_path


/--
[euler_char_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma euler_char_formula_path
  {d : ℤ} :
-- imply
  (h0_dim d : ℤ) - (h1_dim d : ℤ) = d + 1 := by
-- proof
  unfold h0_dim h1_dim
  by_cases hd : 0 ≤ d + 1
  · have h1 : (d + 1).toNat = (d + 1).toNat := rfl
    have h2 : (-d - 1).toNat = 0 := by rw [Int.toNat_eq_zero]; omega
    rw [h2]; push_cast; rw [Int.toNat_of_nonneg hd]; omega
  · push Not at hd
    have h1 : (d + 1).toNat = 0 := by rw [Int.toNat_eq_zero]; omega
    rw [h1]; push_cast
    rw [Int.toNat_of_nonneg (show 0 ≤ -d - 1 by omega)]
    omega


/--
[euler_char_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.euler_char_formula := @_root_.euler_char_formula_path


/--
[h1_vanishes_ge_neg1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h1_vanishes_ge_neg1_path
  {d : ℤ}
-- given
  (hd : -1 ≤ d) :
-- imply
  h1_dim d = 0 := by
-- proof
  unfold h1_dim; rw [Int.toNat_eq_zero]; omega


/--
[h1_vanishes_ge_neg1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h1_vanishes_ge_neg1 := @_root_.h1_vanishes_ge_neg1_path


/--
[ext1_dim_zero_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma ext1_dim_zero_of_le_path
  {a b : ℤ}
-- given
  (h : a ≤ b) :
-- imply
  ext1_dim a b = 0 := by
-- proof
  unfold ext1_dim; exact h1_vanishes_ge_neg1_path (by omega)


/--
[ext1_dim_zero_of_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.ext1_dim_zero_of_le := @_root_.ext1_dim_zero_of_le_path


/--
[pid_torsionFree_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma pid_torsionFree_free_path
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsPrincipalIdealRing R]
  {M : Type*}
  [AddCommGroup M]
  [Module R M]
  [Module.Finite R M]
  [Module.IsTorsionFree R M] :
-- imply
  Module.Free R M :=
-- proof
  inferInstance


/--
[pid_torsionFree_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.pid_torsionFree_free := @_root_.pid_torsionFree_free_path


/--
[SplittingType.le_maxDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma le_maxDegree_path
  {n : ℕ}
  {s : SplittingType (n + 1)}
  {i : Fin (n + 1)} :
-- imply
  s.degrees i ≤ s.maxDegree :=
-- proof
  s.sorted ⟨0, Nat.zero_lt_succ n⟩ i (Fin.zero_le i)


/--
[SplittingType.le_maxDegree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.SplittingType.le_maxDegree := @_root_.le_maxDegree_path


/--
[h0_split_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_split_decomp_path
  {n : ℕ}
  {s : SplittingType (n + 1)}
  {t : ℤ} :
-- imply
  s.h0_twisted t = h0_dim (s.maxDegree + t) + s.tail.h0_twisted t := by
-- proof
  simp only [SplittingType.h0_twisted, SplittingType.tail, SplittingType.maxDegree,
    Fin.sum_univ_succ]; rfl


/--
[h0_split_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_split_decomp := @_root_.h0_split_decomp_path


/--
[h1_split_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h1_split_decomp_path
  {n : ℕ}
  {s : SplittingType (n + 1)}
  {t : ℤ} :
-- imply
  s.h1_twisted t = h1_dim (s.maxDegree + t) + s.tail.h1_twisted t := by
-- proof
  simp only [SplittingType.h1_twisted, SplittingType.tail, SplittingType.maxDegree,
    Fin.sum_univ_succ]; rfl


/--
[h1_split_decomp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h1_split_decomp := @_root_.h1_split_decomp_path


/--
[inductive_ext1_vanishing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma inductive_ext1_vanishing_path
  {n : ℕ}
  {s : SplittingType (n + 1)} :
-- imply
  ∑ i : Fin n, ext1_dim (s.tail.degrees i) s.maxDegree = 0 := by
-- proof
  apply Finset.sum_eq_zero
  intro i _
  apply ext1_dim_zero_of_le_path
  exact s.le_maxDegree (Fin.succ i)


/--
[inductive_ext1_vanishing](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.inductive_ext1_vanishing := @_root_.inductive_ext1_vanishing_path


/--
[degrees_le_zero_of_h0_twist_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma degrees_le_zero_of_h0_twist_vanish_path
  {n : ℕ}
  {degrees : Fin n → ℤ}
-- given
  (h : h0_total (fun i => degrees i - 1) = 0) :
-- imply
  ∀ i, degrees i ≤ 0 := by
-- proof
  intro i
  by_contra h_pos
  push Not at h_pos
  have h1 : 0 < h0_dim (degrees i - 1) := h0_dim_pos_path (by omega)
  have h2 : h0_dim (degrees i - 1) ≤ h0_total (fun j => degrees j - 1) := by
    unfold h0_total
    exact Finset.single_le_sum (f := fun j => h0_dim (degrees j - 1))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega


/--
[degrees_le_zero_of_h0_twist_vanish](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.degrees_le_zero_of_h0_twist_vanish := @_root_.degrees_le_zero_of_h0_twist_vanish_path


/--
[split_riemann_roch](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma split_riemann_roch_path
  {n : ℕ}
  {s : SplittingType n}
  {t : ℤ} :
-- imply
  (s.h0_twisted t : ℤ) - (s.h1_twisted t : ℤ) = ∑ i, (s.degrees i + t + 1) := by
-- proof
  unfold SplittingType.h0_twisted SplittingType.h1_twisted
  push_cast
  rw [← Finset.sum_sub_distrib]
  congr 1; ext i
  exact euler_char_formula_path (s.degrees i + t)


/--
[split_riemann_roch](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.split_riemann_roch := @_root_.split_riemann_roch_path


/--
[split_total_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma split_total_degree_path
  {n : ℕ}
  {s : SplittingType n} :
-- imply
  (s.h0_twisted 0 : ℤ) - (s.h1_twisted 0 : ℤ) = (∑ i, s.degrees i) + n := by
-- proof
  rw [split_riemann_roch_path]
  simp [Finset.sum_add_distrib, Finset.sum_const]


/--
[split_total_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.split_total_degree := @_root_.split_total_degree_path


/--
[split_euler_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma split_euler_additive_path
  {n : ℕ}
  {s : SplittingType (n + 1)}
  {t : ℤ} :
-- imply
  (s.h0_twisted t : ℤ) - (s.h1_twisted t : ℤ) = ((h0_dim (s.maxDegree + t) : ℤ) - (h1_dim (s.maxDegree + t) : ℤ)) + ((s.tail.h0_twisted t : ℤ) - (s.tail.h1_twisted t : ℤ)) := by
-- proof
  rw [h0_split_decomp_path, h1_split_decomp_path]
  push_cast; ring


/--
[split_euler_additive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.split_euler_additive := @_root_.split_euler_additive_path


/--
[normalized_has_section](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma normalized_has_section_path
  {n : ℕ}
  {s : SplittingType (n + 1)}
-- given
  (h_max : s.maxDegree = 0) :
-- imply
  0 < s.h0_twisted 0 := by
-- proof
  unfold SplittingType.h0_twisted
  set a0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have h1 : 0 < h0_dim (s.degrees a0 + 0) := by
    simp [show s.degrees a0 = 0 from h_max]; exact h0_dim_pos_path le_rfl
  have h2 : h0_dim (s.degrees a0 + 0) ≤ ∑ i, h0_dim (s.degrees i + 0) :=
    Finset.single_le_sum (f := fun i => h0_dim (s.degrees i + 0))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ a0)
  linarith


/--
[normalized_has_section](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.normalized_has_section := @_root_.normalized_has_section_path


/--
[h0_dim_matches_cohomology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_dim_matches_cohomology_path
  {k : Type}
  [Field k]
  {d : ℤ}
-- given
  (hd : 0 ≤ d) :
-- imply
  (h0_dim d : ℕ) = Module.finrank k (SheafCohomology.H0 k d) := by
-- proof
  rw [SheafCohomology.finrank_H0_of_nonneg k d hd]; rfl


/--
[h0_dim_matches_cohomology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_dim_matches_cohomology := @_root_.h0_dim_matches_cohomology_path


/--
[h0_dim_matches_cohomology_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h0_dim_matches_cohomology_neg_path
  {k : Type}
  [Field k]
  {d : ℤ}
-- given
  (hd : d < 0) :
-- imply
  (h0_dim d : ℕ) = Module.finrank k (SheafCohomology.H0 k d) := by
-- proof
  rw [SheafCohomology.finrank_H0_of_neg k d hd, h0_dim_nonpos_path (by omega)]


/--
[h0_dim_matches_cohomology_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h0_dim_matches_cohomology_neg := @_root_.h0_dim_matches_cohomology_neg_path


/--
[h1_dim_matches_cohomology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h1_dim_matches_cohomology_path
  {k : Type}
  [Field k]
  {d : ℤ}
-- given
  (hd : 0 ≤ d) :
-- imply
  (h1_dim d : ℕ) = Module.finrank k (SheafCohomology.H1 k d) := by
-- proof
  rw [SheafCohomology.finrank_H1_of_nonneg k d hd, main hd]


/--
[h1_dim_matches_cohomology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
public abbrev GBExistence.h1_dim_matches_cohomology := @_root_.h1_dim_matches_cohomology_path


/--
[h1_dim_matches_cohomology_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/GBSplittingExistence.lean)
-/
@[path]
private lemma h1_dim_matches_cohomology_neg_path
  {k : Type}
  [Field k]
  {d : ℤ}
-- given
  (hd : d < 0) :
-- imply
  (h1_dim d : ℕ) = Module.finrank k (SheafCohomology.H1 k d) := by
-- proof
  rw [SheafCohomology.finrank_H1_of_neg k d hd]; rfl


-- created on 2026-10-23
-- updated on 2026-12-30