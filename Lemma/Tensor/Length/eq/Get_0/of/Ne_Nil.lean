module
public import Initialize.Tactic.Attr.Basic
public import Def.Tensor.Nat
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Lemma.List.Ne_Nil.is.GtLength_0
open List


/--
attribute generated:
- [path](?lemma=Tensor.Length.eq.Get_0.of.Ne_Nil)
- [comm](?lemma=Tensor.Get_0.eq.Length.of.Ne_Nil)
-/
@[path, comm]
private lemma main
-- given
  (h : s ≠ [])
  (X : Tensor α s) :
-- imply
  X.length = s.get ⟨0, GtLength_0.of.Ne_Nil h⟩ := by
-- proof
  simp [Tensor.length]
  cases s
  ·
    contradiction
  ·
    cases X
    simp

@[path, comm]
private lemma ndarray
-- given
  (h : s ≠ [])
  (X : NDArray α s) :
-- imply
  X.length = s.get ⟨0, GtLength_0.of.Ne_Nil h⟩ := by
-- proof
  simp [NDArray.length]
  cases s
  ·
    contradiction
  ·
    simp


-- created on 2025-10-10
-- updated on 2026-12-09
