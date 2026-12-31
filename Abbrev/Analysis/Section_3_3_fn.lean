module

public import Abbrev.Analysis.Section_3_1_api
public import Theorem.Analysis.Tools.ExistsUnique.Part2
public import Notation.Analysis.Section_3_3
public import Abbrev.Set.FunctionNatS
public import Abbrev.Function.Prop
public import Abbrev.Chapter3.Type
public import Abbrev.Chapter3.FunctionFin3Brace_4
public import Abbrev.Chapter3.FunctionFin2Brace_34
public import Abbrev.Chapter3.FunctionFin3Brace_45
public import Abbrev.Function.Function.Subset
public import Abbrev.Function.Function.Set
public import Lemma.Nat.P333a.Unique
public import Lemma.Set.P333c.Unique
public import Lemma.Nat.P335.Unique

@[expose] public section


namespace Chapter3

variable [SetTheory]

open SetTheory

open SetTheory.Set

abbrev SetTheory.Set.f_3_3_3a : Function Nat Nat :=
  Function.mk P_3_3_3a (fun x ↦ _root_.Nat.P333a.Unique (x := x))

abbrev SetTheory.Set.f_3_3_3c : Function (Nat \ {(0:Object)}: Set) Nat :=
  Function.mk P_3_3_3c (fun x ↦ _root_.Set.P333c.Unique (x := x))

abbrev SetTheory.Set.f_3_3_5 : Function Nat Nat :=
  Function.mk P_3_3_5 (fun x ↦ _root_.Nat.P335.Unique (x := x))

end Chapter3
