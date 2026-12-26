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
public import Lemma.Set.IffVal.in.Specify
public import Lemma.Set.In.of.In_Specify
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.specification_axiom''](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {A:Chapter3.Set}
  {x:Object}
-- given
  (P: A → Prop) :
-- imply
  x ∈ A.specify P ↔ ∃ h:x ∈ A, P ⟨ x, h ⟩ := by
-- proof
    constructor
    ·
      intro h
      use In.of.In_Specify h
      simp [←IffVal.in.Specify P, h]
    intro ⟨ h, hP ⟩
    simpa [←IffVal.in.Specify P] using hP


-- created on 2026-10-22
-- updated on 2026-11-30
