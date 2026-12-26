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
[Chapter3.SetTheory.Set.mem_sdiff](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x:Object}
  {X Y:Chapter3.Set} :
-- imply
  x ∈ (X \ Y) ↔ (x ∈ X ∧ x ∉ Y) := by
-- proof
    constructor
    ·
      intro h
      have h' := In.of.In_Specify h
      simp [h']
      exact (IffVal.in.Specify (x := ⟨x, h'⟩) _).mp h
    intro ⟨ hX, hY ⟩
    exact (IffVal.in.Specify (x := ⟨x, hX⟩) (fun x ↦ x.val ∉ Y)).mpr hY


-- created on 2026-10-22
-- updated on 2026-11-30
