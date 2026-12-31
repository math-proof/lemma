module
public import Def.Tensor.Tensor.Function
public import Def.Tensor.Tensor.Tensor.Function_Function
public import Def.FunctionFin_Tensor.Tensor_Cons
public import Def.ListNat.ListNat.ListNat
public import Def.Tensor.Type
public import Lemma.Tensor.Eq.is.EqDataS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Eq.is.Item)
- [comm](?lemma=Tensor.Item.is.Eq)
- [mp](?lemma=Tensor.Item.of.Eq)
- [mpr](?lemma=Tensor.Eq.of.Item)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (A B : Tensor α []) :
-- imply
  A = B ↔ A.item = B.item := by
-- proof
  constructor
  ·
    intro h
    rw [h]
  ·
    intro h
    apply Eq.of.EqDataS
    ext i
    have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst this
    exact h

@[path, comm, mp, mpr]
private lemma ndarray
-- given
  (A B : NDArray α []) :
-- imply
  A = B ↔ A.item = B.item := by
-- proof
  constructor
  ·
    intro h
    rw [h]
  ·
    intro h
    cases A with
    | mk AData =>
      cases B with
      | mk BData =>
        congr 1
        funext i
        have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst this
        exact h


-- created on 2026-09-07
-- updated on 2026-12-12
