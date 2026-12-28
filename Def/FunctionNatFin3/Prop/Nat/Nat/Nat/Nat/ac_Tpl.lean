module
public import Abbrev.Combinatorics.Words.TernaryAbelianCubeFreeLowerBound
public import Def.FunctionNatFin3.ProdIntS.Nat.Nat.Nat
@[expose] public section


def Function.ac_realizes (ω : ℕ → Fin 3) (t : MetaMathlibExt.ac_Tpl) (i0 i1 i2 i3 : ℕ) : Prop :=
  ω i0 = t.1.1 ∧ ω i1 = t.1.2.1 ∧ ω i2 = t.1.2.2.1 ∧ ω i3 = t.1.2.2.2 ∧
    Function.ac_pdiff ω i0 i1 i2 = t.2.1 ∧ Function.ac_pdiff ω i1 i2 i3 = t.2.2
