import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.EqGet1_1
import Lemma.Tensor.EqGetStack
import Def.ListNat.SimeqSize_FinProd
import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.List.EqCons_Tail.NeLength_0
import Def.Tensor.Tensor.FunctionIntFunction_Bool.Int
import Instance.Data.Nat.Nat
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Tensor.Tensor.Int
open Tensor


@[path]
private lemma main
  [AddMonoidWithOne α]
-- given
  (n : ℕ)
  (d : ℤ) :
-- imply
  (1 : Tensor α [n, n]).triu d = [i < n] [j < n] ((j - i : ℤ) ≥ d : Bool) := by
-- proof
  unfold Tensor.triu
  simp [Tensor.masked_fill]
  apply Eq.of.All_EqGetS.fin
  intro i
  have hrow := EqGetStack.fin (f := fun k : Fin n =>
    [j < n] if (j : ℤ) - (k : ℤ) < d then (0 : Tensor α []) else
      ((1 : Tensor α [n, n]).get ⟨k, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩) i
  have hrow' := EqGetStack.fin (f := fun k : Fin n =>
    [j < n] ((decide (d ≤ (j : ℤ) - (k : ℤ))).toNat : Tensor α [])) i
  refine hrow.trans ?_
  refine Eq.trans ?_ hrow'.symm
  apply Eq.of.All_EqGetS.fin
  intro j
  have hcol := EqGetStack.fin (f := fun k : Fin n =>
    if (k : ℤ) - (i : ℤ) < d then (0 : Tensor α []) else
      ((1 : Tensor α [n, n]).get ⟨i, by simp [Tensor.length]⟩).get ⟨k, by simp [Tensor.length]⟩) j
  have hcol' := EqGetStack.fin (f := fun k : Fin n =>
    ((decide (d ≤ (k : ℤ) - (i : ℤ))).toNat : Tensor α [])) j
  refine hcol.trans ?_
  refine Eq.trans ?_ hcol'.symm
  if h_u : ((j : ℤ) - (i : ℤ) < d) then
    refine Eq.trans (ite_eq_left h_u) ?_
    have h_u' : ¬d ≤ ((j : ℤ) - (i : ℤ)) := by
      linarith
    simp [h_u']
  else
    refine Eq.trans (ite_eq_right h_u) ?_
    have h1 := (congrArg (fun T : Tensor α [n] => T.get ⟨j, by simp [Tensor.length]⟩)
        (EqGet1_1.fin (s := [n, n]) ⟨i, by simp [Tensor.length]⟩)).trans
        (EqGet1_1.fin (s := [n]) ⟨j, by simp [Tensor.length]⟩)
    refine h1.trans ?_
    have h_u' : d ≤ ((j : ℤ) - (i : ℤ)) := by
      linarith
    simp [h_u']
    rfl

@[path]
private lemma ndarray
  [AddMonoidWithOne α]
-- given
  (n : ℕ)
  (d : ℤ) :
-- imply
  (1 : NDArray α [n, n]).triu d = [i : n] [j : n] ((j - i : ℤ) ≥ d : Bool) := by
-- proof
  unfold NDArray.triu
  unfold NDArray.masked_fill
  apply congrArg NDArray.mk
  funext k
  simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, List.length_cons, List.length_nil, lt_self_iff_false, ↓reduceIte,
    List.prod_cons, List.prod_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.headD_eq_head?_getD, List.head?_cons, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    decide_eq_true_eq, Nat.div_one, mul_one, Nat.mod_one]
  change (if ((k.val % n : ℕ) : ℤ) - ((k.val / n % n : ℕ) : ℤ) < d then (0 : α) else (1 : α)) =
    (((decide (d ≤ ((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ))).toNat : ℕ) : α)
  have hk : k.val < n * n := by simpa using k.isLt
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp at hk
  have hmod : k.val / n % n = k.val / n :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr hk)
  rw [hmod]
  split_ifs with h_u
  ·
    have h_u : ¬d ≤ ((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ) := by
      linarith
    simp only [h_u]
    simp
  ·
    have h_u : d ≤ ((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ) := by
      linarith
    simp only [h_u]
    simp


-- created on 2026-01-03
-- updated on 2026-12-28
