module
public import Def.Set.Simeq_Function
@[expose] public section


namespace Chapter3

noncomputable abbrev SetTheory.Set.pow_fun_equiv' [SetTheory] (A B : SetTheory.Set) : ↑(A ^ B) ≃ (B → A) :=
  pow_fun_equiv (A:=A) (B:=B)

end Chapter3
