module
public import Lemma.List.Eq.EqGetElemQueRange
public import Lemma.List.GetElemEnumerate.eq.Some.of.GtLength
public import Lemma.Nat.EqMod.of.Lt
public import Lemma.Fin.Eq.Eq_Val
open List Nat Fin Set
public section


@[path]
private lemma main
  {h₀ : List α}
  {f : Fin (h₀.length + 1) × α → β}
  {g : Fin h₀.length × α → β}
-- given
  (h : ∀ (i : Fin h₀.length) (a : α), f ⟨⟨i + 1, by exact Nat.add_lt_add_right i.isLt 1⟩, a⟩ = g ⟨i, a⟩)
  (h₁ : α) :
-- imply
  (h₁ :: h₀).enumerate.map f = f ⟨0, h₁⟩ :: h₀.enumerate.map g := by
-- proof
  ext i c
  match h_match : i with
  | 0 =>
    simp_all
    constructor
    ·
      intro hi
      let ⟨i, b, hi, hc⟩ := hi
      simp [List.enumerate] at hi
      let ⟨hi, hb⟩ := hi
      rwa [hi, hb]
    ·
      intro hi
      use 0, h₁
      constructor
      ·
        simp [List.enumerate]
      ·
        assumption
  | .succ i' =>
    simp_all
    constructor
    ·
      intro hi
      let ⟨i, b, hi, hc⟩ := hi
      simp [List.enumerate] at hi
      let ⟨i, h_succ, _, hi, hb⟩ := hi
      have h_succ := Eq.EqGetElemQueRange h_succ
      have hi' : i' < h₀.length := by
        simp_all
        linarith
      use ⟨i', hi'⟩, h₀[i']
      have h := h ⟨i', hi'⟩ h₀[i']
      constructor
      ·
        rw [GetElemEnumerate.eq.Some.of.GtLength]
      ·
        rw [← hc]
        rw [hi]
        rw [hb]
        simp [← h_succ]
        simp_all
    ·
      intro hi
      let ⟨i', b, hi, hc⟩ := hi
      simp [List.enumerate] at hi
      let ⟨i, h_some, h_lt, hi, hb⟩ := hi
      have h := h i' h₀[i']
      use ⟨i, by omega⟩ + 1, h₀[i]
      constructor
      ·
        simp [Eq.EqGetElemQueRange h_some]
        have h_lt : i + 1 < (h₁ :: h₀).length := by
          simp_all
        have h_enum := GetElemEnumerate.eq.Some.of.GtLength h_lt
        refine h_enum.trans ?_
        simp
        congr
        have h_lt : i + 1 < h₀.length + 1 := by simp_all
        simp [EqMod.of.Lt h_lt]
      ·
        rw [← hc]
        simp [hi]
        simp [← hb]
        simp at h
        simp_all
        rw [← h]
        congr
        apply Eq.Eq_Val
        simp [HAdd.hAdd]
        simp [Add.add]
        simp [Fin.add]
        simp_all


-- created on 2025-06-02
-- updated on 2026-12-31
