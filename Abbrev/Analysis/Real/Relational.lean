module

public import Lemma.Rat.Div.eq.One.of.Ne_0
public import Lemma.Rat.InvDiv.eq.Div
public import Lemma.Rat.MulDivS.eq.Div.of.Ne_0
public import Lemma.Hyperreal.EqStdPart
public import Lemma.Hyperreal.InfinitesimalSub.EqStdPart.NotInfinite
public import Lemma.Hyperreal.EqStdPart_0
public import Lemma.Hyperreal.StdPartInv.eq.Inv.EqStdPart
public import Lemma.Hyperreal.Infinitesimal0
public import Lemma.Hyperreal.Function_0
public import Lemma.Nat.NotLt.is.Ge
@[expose] public section

open Hyperreal Rat Nat Int


abbrev XEq (α : Sort u) := Setoid α

namespace XEq
export Setoid (symm trans)
end XEq

