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
public import Lemma.Set.All_Empty
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.nonempty_of_inhabited](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X:Chapter3.Set}
  {x:Object}
-- given
  (h:x ∈ X) :
-- imply
  X ≠ ∅ := by
-- proof
    intro hX
    exact _root_.Set.All_Empty x (hX ▸ h)


-- created on 2026-10-22
-- updated on 2026-11-30
