module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Analysis.Section_2_3.Part2
public import Instance.HomogeneousPow.Nat
public import Lemma.Nat.MulAddEqAddMulS
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.Eq0Add
public import Lemma.Nat.Eq_Add
public import Theorem.Nat.Mul.eq.AddMul
public import Lemma.Nat.EqMul__0
open Chapter2.Nat Nat
public section


/--
[Nat.add_mul](https://github.com/teorth/analysis/blob/main/Analysis/Section_2_3.lean)
-/
@[path]
private lemma main
  {a b c: Chapter2.Nat} :
-- imply
  (a + b)*c = a*c + b*c := by
-- proof
    revert a
    apply All.of.All_Nat_induction
    · rw [Eq0Add, EqMul__0, Eq0Add]
    intro a ih
    rw [Eq_Add, Mul.eq.AddMul, ih, Mul.eq.AddMul]
    ac_rfl


-- created on 2026-10-22
-- updated on 2026-11-30
