module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.Section_3_1.Part2
public import Instance.NatCast.Nat
public import Instance.Coe.Nat.Nat
public import Instance.NatCast.Object
public import Instance.OfNat.Object.Type
public import Instance.Coe.Set.Set_Object
public import Instance.OfNat.Nat.Type
public import Lemma.Nat.EqNat
public import Lemma.Nat.Eq_Nat
public import Lemma.Nat.Nat.eq.Object
public import Lemma.Nat.OfNat.eq.Object
open Chapter3.SetTheory.Set Chapter3.SetTheory Nat
public section


/--
[Chapter3.SetTheory.Set.nat_coe_eq_iff'](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {m: Chapter3.Nat}
  {n : ℕ} :
-- imply
  (m:Object) = (OfNat.ofNat n:Object) ↔ (m:ℕ) = OfNat.ofNat n := by
-- proof
    constructor
    ·
      intro h
      rw [_root_.Nat.OfNat.eq.Object] at h
      have hm : m = (n : Chapter3.Nat) := by
        apply Subtype.ext
        simpa [_root_.Nat.Nat.eq.Object] using h
      have hmn : (m : ℕ) = n := by
        simpa [hm] using EqNat
      rw [hmn]
      show n = n
      rfl
    ·
      intro h
      have hm : m = (n : Chapter3.Nat) := by
        have : m = ((m : ℕ) : Chapter3.Nat) := Eq_Nat.symm
        rw [this, h]
        rfl
      simpa [hm, _root_.Nat.Nat.eq.Object] using _root_.Nat.OfNat.eq.Object.symm


-- created on 2026-10-22
-- updated on 2026-11-30
