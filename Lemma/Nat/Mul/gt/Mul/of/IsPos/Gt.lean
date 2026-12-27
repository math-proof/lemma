module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.Lt.is.Any_Eq_AddAndNe
public import Lemma.Nat.GtIffLt
public import Lemma.Nat.IsPos.is.Ne_0
public import Lemma.Nat.Eq_Add0
public import Lemma.Nat.EqAddMulAddMulS
public import Lemma.Nat.Mul.eq.AddMul
public import Lemma.Nat.Eq_0.Eq_0.of.EqAdd_0
public import Lemma.Nat.Eq.of.Add
open Chapter2.Nat Nat
public section


/--
[Nat.mul_gt_mul_of_pos_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {a b c : Chapter2.Nat}
-- given
  (h : a > b)
  (hc : c.IsPos) :
-- imply
  a * c > b * c := by
-- proof
  rw [GtIffLt, Lt.is.Any_Eq_AddAndNe] at h ⊢
  obtain ⟨⟨d, hd⟩, hne⟩ := h
  have hd0 : d ≠ 0 := by
    intro h0
    apply hne
    rw [hd, h0, Eq_Add0]
  have hdc : d * c ≠ 0 := by
    intro hcd
    cases d with
    | zero =>
      exact hd0 rfl
    | succ e =>
      rw [Mul.eq.AddMul] at hcd
      obtain ⟨_, hc0⟩ := Eq_0.Eq_0.of.EqAdd_0 hcd
      rw [IsPos.is.Ne_0] at hc
      exact hc hc0
  refine ⟨⟨d * c, ?_⟩, ?_⟩
  ·
    rw [hd, EqAddMulAddMulS]
  ·
    intro heq
    have : b * c + d * c = b * c + 0 := by
      rw [Eq_Add0, ← EqAddMulAddMulS, ← hd, heq]
    exact hdc (Eq.of.Add this)


-- created on 2026-10-22
-- updated on 2026-11-29
