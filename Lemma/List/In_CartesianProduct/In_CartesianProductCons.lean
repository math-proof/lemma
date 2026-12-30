module
public import Lemma.List.In_CartesianProduct.is.EqLengthS.et.All_LtGetS
open Set List
public section


@[path]
private lemma main
  {x₀ s₀ : ℕ}
  {x s : List ℕ}
-- given
  (h : (x₀ :: x) ∈ (s₀ :: s).cartesianProduct) :
-- imply
  x ∈ s.cartesianProduct := by
-- proof
  obtain ⟨h_eq, h_all⟩ := (List.In_CartesianProduct.is.EqLengthS.et.All_LtGetS (x₀ :: x) (s₀ :: s)).mp h
  apply (List.In_CartesianProduct.is.EqLengthS.et.All_LtGetS x s).mpr
  constructor
  ·
    simp at h_eq
    assumption
  ·
    intro i h_x h_s
    have h := h_all (i + 1) (by simp_all) (by simp_all)
    simp_all


-- created on 2025-06-14
-- updated on 2026-12-30
