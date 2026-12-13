import Theorem.Data.Set.Sets
import Initialize.Tactic.Attr.Basic
open Bool


@[path]
private lemma main
  {f : ℤ → Prop}
  {a b : ℤ}
-- given
  (h : ∃ i ∈ Set.Ico a b, f i) :
-- imply
  ∃ i ∈ Set.Ico (1 - b) (1 - a), f (-i) := by
-- proof
  obtain ⟨i, hi, hf⟩ := h
  refine ⟨-i, ?_, by rwa [neg_neg]⟩
  simp only [Set.mem_Ico] at hi ⊢
  omega

@[path]
private lemma given
  {f : ℤ → Prop}
  {a b : ℤ}
-- given
  (h : ∃ i ∈ Set.Ico (1 - b) (1 - a), f (-i)) :
-- imply
  ∃ i ∈ Set.Ico a b, f i := by
-- proof
  obtain ⟨i, hi, hf⟩ := h
  refine ⟨-i, ?_, hf⟩
  simp only [Set.mem_Ico] at hi ⊢
  omega

@[path]
private lemma exists_mem_icc_of_exists_mem_ico_subst
  [Preorder α]
  {a b : α}
  {p : α → Prop}
-- given
  (h : ∃ x ∈ Ico a b, p x) :
-- imply
  ∃ y ∈ Icc a b, p y := by
-- proof
  obtain ⟨x, hx, hp⟩ := h
  exact ⟨x, Set.Ico_subset_Icc_self hx, hp⟩

@[path]
private lemma exists_mem_icc_of_exists_mem_ico
  [Preorder α]
  {a b : α}
  {p : α → Prop}
-- given
  (h : ∃ x ∈ Ico a b, p x) :
-- imply
  ∃ x ∈ Icc a b, p x := by
-- proof
  obtain ⟨x, hx, hp⟩ := h
  exact ⟨x, Set.Ico_subset_Icc_self hx, hp⟩

@[path]
private lemma exists_mem_ico_of_exists_mem_ico_c_sub
  {f : ℤ → Prop}
  {a b c : ℤ}
-- given
  (h : ∃ n ∈ Set.Ico a b, f n) :
-- imply
  ∃ n ∈ Set.Ico (c + 1 - b) (c + 1 - a), f (c - n) := by
-- proof
  obtain ⟨n, hn, hf⟩ := h
  refine ⟨c - n, ?_, by rwa [sub_sub_cancel]⟩
  simp only [Set.mem_Ico] at hn ⊢
  omega

@[path]
private lemma real
  {f : ℝ → Prop}
  {a b c : ℝ}
-- given
  (h : ∃ x ∈ Set.Ioc a b, f x) :
-- imply
  ∃ x ∈ Set.Ico (c - b) (c - a), f (c - x) := by
-- proof
  obtain ⟨x, hx, hf⟩ := h
  refine ⟨c - x, ?_, by rwa [sub_sub_cancel]⟩
  simp only [Set.mem_Ico, Set.mem_Ioc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]


-- created on 2019-02-13
-- updated on 2026-12-14
