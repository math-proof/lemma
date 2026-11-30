module

public import Lemma.Rat.Div.eq.One.of.Ne_0
public import Lemma.Rat.InvDiv.eq.Div
public import Lemma.Rat.MulDivS.eq.Div.of.Ne_0
public import Lemma.Hyperreal.EqSt.of.InfinitesimalSub
public import Lemma.Hyperreal.InfinitesimalSub.of.EqSt.NotInfinite
public import Lemma.Hyperreal.EqSt_0.of.Infinite
public import Lemma.Hyperreal.StInv.eq.Inv.of.EqSt
public import Lemma.Hyperreal.Infinitesimal0
public import Lemma.Hyperreal.Infinitesimal.of.InfinitesimalSubDiv.Infinitesimal
public import Lemma.Nat.NotLt.is.Ge
@[expose] public section

open Hyperreal Rat Nat Int


abbrev XEq (α : Sort u) := Setoid α

namespace XEq
export Setoid (symm trans)
end XEq

