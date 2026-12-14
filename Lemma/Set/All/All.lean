import Lemma.Bool.All.et.All.All
open Bool Nat


@[path]
private lemma main
  {f : ℤ → Prop}
  {a b : ℤ}
-- given
  (h : ∀ i ∈ Set.Ico a b, f i) :
-- imply
  ∀ i ∈ Set.Ico (1 - b) (1 - a), f (-i) := by
-- proof
  intro i hi
  apply h
  simp only [Set.mem_Ico] at hi ⊢
  omega

@[path]
private lemma given
  {f : ℤ → Prop}
  {a b : ℤ}
-- given
  (h : ∀ i ∈ Set.Ico (1 - b) (1 - a), f (-i)) :
-- imply
  ∀ i ∈ Set.Ico a b, f i := by
-- proof
  intro i hi
  have h' := h (-i) (by simp only [Set.mem_Ico] at hi ⊢; omega)
  rwa [neg_neg] at h'

@[path]
private lemma all_y
  {A : Set α}
  {B : Set β}
  {f : α → β → Prop}
-- given
  (h : ∀ y, ∀ x ∈ A, f x y) :
-- imply
  ∀ y ∈ B, ∀ x ∈ A, f x y :=
-- proof
  fun y _ => h y

@[path]
private lemma all_y_in_b
  {A : Set α}
  {B : Set β}
  {f : α → β → Prop}
-- given
  (h : ∀ y, ∀ x ∈ A, f x y) :
-- imply
  ∀ y ∈ B, ∀ x ∈ A, f x y :=
-- proof
  fun y _ => h y

@[path]
private lemma real
  {f : ℝ → Prop}
  {a b c : ℝ}
-- given
  (h : ∀ x ∈ Set.Ioc a b, f x) :
-- imply
  ∀ x ∈ Set.Ico (c - b) (c - a), f (c - x) := by
-- proof
  intro x hx
  apply h
  simp only [Set.mem_Ico, Set.mem_Ioc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

@[path]
private lemma swap_forall_binders
  {A : Set α}
  {B : Set β}
  {f : α → β → Prop}
-- given
  (h : ∀ x ∈ A, ∀ y ∈ B, f x y) :
-- imply
  ∀ y ∈ B, ∀ x ∈ A, f x y :=
-- proof
  fun y hy x hx => h x hx y hy

@[path]
private lemma push_right_endpoint
  {a b : ℤ}
  {p : ℤ → Prop}
-- given
  (h₀ : p b)
  (h₁ : ∀ k ∈ Set.Ico a b, p k) :
-- imply
  ∀ k ∈ Set.Ico a (b + 1), p k := by
-- proof
  intro k hk
  if h : k < b then
    exact h₁ k ⟨hk.1, h⟩
  else
    obtain ⟨hka, hku⟩ := hk
    have hkb : k = b := by omega
    simpa only [hkb] using h₀

@[path]
private lemma unshift_left_endpoint
  {a b : ℤ}
  {p : ℤ → Prop}
-- given
  (h₀ : p (a - 1))
  (h₁ : ∀ k ∈ Set.Ico a b, p k) :
-- imply
  ∀ k ∈ Set.Ico (a - 1) b, p k := by
-- proof
  intro k hk
  obtain ⟨hka, hku⟩ := hk
  if h : a ≤ k then
    exact h₁ k ⟨h, hku⟩
  else
    have hka' : k = a - 1 := by omega
    simpa only [hka'] using h₀

@[path]
private lemma all_in_set_of_forall
  {p : α → Prop}
  {S : Set α}
-- given
  (h : ∀ e, p e) :
-- imply
  ∀ e ∈ S, p e := by
-- proof
  have := All.et.All.All.forall_split_q_not_q h fun e => e ∈ S
  exact this.left


-- created on 2018-12-09
-- updated on 2026-12-13
