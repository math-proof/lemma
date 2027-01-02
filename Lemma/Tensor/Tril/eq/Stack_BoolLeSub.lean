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
  (1 : Tensor α [n, n]).tril d = [i < n] [j < n] ((j - i : ℤ) ≤ d : Bool) := by
-- proof
  have hmf : (1 : Tensor α [n, n]).tril d =
      [i < n] [j < n] (if d < (j : ℤ) - (i : ℤ) then (0 : Tensor α []) else
        ((1 : Tensor α [n, n]).get ⟨i, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩) := by
    unfold Tensor.tril Tensor.masked_fill
    simp only [List.length_cons, List.length_nil]
    simp
  rw [hmf]
  apply Eq.of.All_EqGetS.fin
  intro i
  refine Eq.trans (EqGetStack.fin (f := fun k : Fin n =>
    [j < n] if d < (j : ℤ) - (k : ℤ) then (0 : Tensor α []) else
      ((1 : Tensor α [n, n]).get ⟨k, by simp [Tensor.length]⟩).get ⟨j, by simp [Tensor.length]⟩) i) ?_
  symm
  refine Eq.trans (EqGetStack.fin (f := fun k : Fin n =>
    [j < n] ((decide (((j : ℤ) - (k : ℤ)) ≤ d)).toNat : Tensor α [])) i) ?_
  symm
  apply Eq.of.All_EqGetS.fin
  intro j
  refine Eq.trans (EqGetStack.fin (f := fun k : Fin n =>
    if d < (k : ℤ) - (i : ℤ) then (0 : Tensor α []) else
      ((1 : Tensor α [n, n]).get ⟨i, by simp [Tensor.length]⟩).get ⟨k, by simp [Tensor.length]⟩) j) ?_
  symm
  refine Eq.trans (EqGetStack.fin (f := fun k : Fin n =>
    ((decide (((k : ℤ) - (i : ℤ)) ≤ d)).toNat : Tensor α [])) j) ?_
  symm
  split_ifs with h_l
  ·
    have hcond : d < (j : ℤ) - (i : ℤ) := by linarith
    have h2 : ¬ (j : ℤ) ≤ d + (i : ℤ) := by linarith
    simp [hcond, h2]
  ·
    have hcond : ¬ d < (j : ℤ) - (i : ℤ) := by linarith
    have h2 : (j : ℤ) - (i : ℤ) ≤ d := by linarith
    simp [hcond, h2]
    let hSh1 : [n, n].tail = [n] := rfl
    let hSh2 : [n].tail = [] := rfl
    let h1 : @Eq (Tensor α [n]) ((1 : Tensor α [n, n]).get ⟨(i : ℕ), by simp [Tensor.length]⟩) (1 : Tensor α [n]) :=
      hSh1 ▸ EqGet1_1.fin (s := [n, n]) (i := ⟨(i : ℕ), by simp [Tensor.length]⟩)
    let h2' : @Eq (Tensor α []) ((1 : Tensor α [n]).get ⟨(j : ℕ), by simp [Tensor.length]⟩) (1 : Tensor α []) :=
      hSh2 ▸ EqGet1_1.fin (s := [n]) (i := ⟨(j : ℕ), by simp [Tensor.length]⟩)
    refine Eq.trans (congrArg (fun M : Tensor α [n] => M.get ⟨(j : ℕ), by simp [Tensor.length]⟩) h1) ?_
    exact h2'

@[path]
private lemma ndarray
  [AddMonoidWithOne α]
-- given
  (n : ℕ)
  (d : ℤ) :
-- imply
  (1 : NDArray α [n, n]).tril d = [i : n] [j : n] ((j - i : ℤ) ≤ d : Bool) := by
-- proof
  unfold NDArray.tril
  unfold NDArray.masked_fill
  apply congrArg NDArray.mk
  funext k
  simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, List.length_cons, List.length_nil, lt_self_iff_false, ↓reduceIte,
    List.prod_cons, List.prod_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.headD_eq_head?_getD, List.head?_cons, Option.getD_some, List.drop_succ_cons, List.drop_zero,
    gt_iff_lt, decide_eq_true_eq, Nat.div_one, mul_one, Nat.mod_one]
  change (if d < ((k.val % n : ℕ) : ℤ) - ((k.val / n % n : ℕ) : ℤ) then (0 : α) else (1 : α)) =
    (((decide (((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ) ≤ d)).toNat : ℕ) : α)
  have hk : k.val < n * n := by simpa using k.isLt
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    simp at hk
  have hmod : k.val / n % n = k.val / n :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul hn).mpr hk)
  rw [hmod]
  split_ifs with h_l
  ·
    have h_l : ¬(((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ) ≤ d) := by
      linarith
    simp only [h_l]
    simp
  ·
    have h_l : ((k.val % n : ℕ) : ℤ) - ((k.val / n : ℕ) : ℤ) ≤ d := by
      linarith
    simp only [h_l]
    simp


-- created on 2026-01-03
-- updated on 2026-12-28
