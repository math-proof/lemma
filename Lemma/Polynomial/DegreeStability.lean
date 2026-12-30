module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Algebra.Polynomial.L1Norm
public import Lemma.Polynomial.L1Norm
open Polynomial


/--
[natDegree_eq_of_monic_of_l1Norm_sub_lt_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/Polynomial/DegreeStability.lean)
-/
@[path]
private lemma main
  [Ring K] [Nontrivial K]
  {v : AbsoluteValue K ℝ}
  {f g : Polynomial K}
-- given
  (h_f : f.Monic)
  (h_g : g.Monic)
  (h : 1 > l1Norm v (f - g)) :
-- imply
  f.natDegree = g.natDegree := by
-- proof
  apply le_antisymm
  ·
    by_contra h_le
    push Not at h_le
    have h0 : g.coeff f.natDegree = 0 := coeff_eq_zero_of_natDegree_lt h_le
    have h_coeff : (f - g).coeff f.natDegree = 1 := by
      rw [coeff_sub, h_f.coeff_natDegree, h0, sub_zero]
    have h_mem : f.natDegree ∈ (f - g).support :=
      mem_support_iff.mpr (by simp [h_coeff])
    have h_bound := Finset.single_le_sum (s := (f - g).support)
      (f := fun i => v ((f - g).coeff i)) (fun i _ => v.nonneg _) h_mem
    rw [l1Norm_def] at h
    simpa [h_coeff] using h_bound.trans_lt h
  ·
    by_contra h_le
    push Not at h_le
    have h0 : f.coeff g.natDegree = 0 := coeff_eq_zero_of_natDegree_lt h_le
    have h_coeff : (f - g).coeff g.natDegree = -1 := by
      rw [coeff_sub, h0, h_g.coeff_natDegree, zero_sub]
    have h_mem : g.natDegree ∈ (f - g).support :=
      mem_support_iff.mpr (by simp [h_coeff])
    have h_bound := Finset.single_le_sum (s := (f - g).support)
      (f := fun i => v ((f - g).coeff i)) (fun i _ => v.nonneg _) h_mem
    rw [l1Norm_def] at h
    simpa [h_coeff] using h_bound.trans_lt h


-- created on 2026-10-20
-- updated on 2026-12-29
