import Lemma.Tensor.EqMaskedFill.of.LtLength_2
import Lemma.Tensor.MapStack.eq.Stack_Map
import Lemma.Tensor.GetMaskedFill.eq.MaskedFillGet.of.GtLength_2
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.MapMaskedFill.eq.MaskedFillMap.of.EqUFn0'0)
- [comm](?lemma=Tensor.MaskedFillMap.eq.MapMaskedFill.of.EqUFn0'0)
-/
@[path, comm]
private lemma main
  [Zero α]
  [Zero β]
  {f : α → β}
-- given
  (h_f : f 0 = 0)
  (X : Tensor α s)
  (d : ℤ)
  (c : ℤ → ℤ → Bool) :
-- imply
  (X.masked_fill d c).map f = (X.map f).masked_fill d c := by
-- proof
  induction s with
  | nil =>
    unfold Tensor.masked_fill
    simp
  | cons n s ih =>
    if h_len_gt : (n :: s).length > 2 then
      apply Eq.of.All_EqGetS.fin
      intro i
      erw [GetMap.eq.MapGet.fin (X := X.masked_fill d c) (f := f)]
      erw [GetMaskedFill.eq.MaskedFillGet.of.GtLength_2.fin (s := n :: s) h_len_gt X d c]
      erw [ih (X.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt X.EqLength.symm⟩)]
      erw [GetMaskedFill.eq.MaskedFillGet.of.GtLength_2.fin (s := n :: s) h_len_gt (map f X) d c]
      erw [GetMap.eq.MapGet.fin (X := X) (f := f)]
      rfl
    else if h_len_lt : (n :: s).length < 2 then
      simp [EqMaskedFill.of.LtLength_2 h_len_lt]
    else
      have h_s : s.length = 1 := by grind
      match s with
      | [m] =>
        conv_lhs => rw [Tensor.masked_fill]
        conv_rhs => rw [Tensor.masked_fill]
        simp only [h_len_gt, h_len_lt, dite_false]
        have htail1α : Tensor α [n, m].tail = Tensor α [m] :=
          congrArg (Tensor α) (List.tail_cons (a := n) (as := [m]))
        have htail2α : Tensor α [m].tail = Tensor α [] :=
          congrArg (Tensor α) (List.tail_cons (a := m) (as := []))
        have htail1β : Tensor β [n, m].tail = Tensor β [m] :=
          congrArg (Tensor β) (List.tail_cons (a := n) (as := [m]))
        have htail2β : Tensor β [m].tail = Tensor β [] :=
          congrArg (Tensor β) (List.tail_cons (a := m) (as := []))
        let L (i : Fin n) : Tensor α [m] :=
          let Y : Tensor α [m] := cast htail1α (X.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt X.EqLength.symm⟩)
          Stack m (fun j : Fin m =>
            if c (j.val - i.val) d then 0
            else cast htail2α (Y.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Y.EqLength.symm⟩))
        let R (i : Fin n) : Tensor β [m] :=
          let Z : Tensor β [m] := cast htail1β ((map f X).get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (map f X).EqLength.symm⟩)
          Stack m (fun j : Fin m =>
            if c (j.val - i.val) d then 0
            else cast htail2β (Z.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Z.EqLength.symm⟩))
        have hL : map f (Stack n L) = Stack n (fun i => map f (L i)) :=
          MapStack.eq.Stack_Map (f := f) (X := L)
        have hstep : (fun i : Fin n => map f (L i)) = R := by
          funext i
          let Y : Tensor α [m] := cast htail1α (X.get ⟨i.val, Nat.lt_of_lt_of_eq i.isLt X.EqLength.symm⟩)
          have hi : map f (L i) = Stack m (fun j : Fin m => map f (if c (j.val - i.val) d then (0 : Tensor α []) else cast htail2α (Y.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Y.EqLength.symm⟩))) :=
            MapStack.eq.Stack_Map (f := f) (X := fun j : Fin m => if c (j.val - i.val) d then (0 : Tensor α []) else cast htail2α (Y.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Y.EqLength.symm⟩))
          refine Eq.trans hi ?_
          congr 1
          funext j
          split_ifs with h
          ·
            apply Eq.of.EqDataS
            dsimp [Tensor.map]
            ext k
            fin_cases k
            exact h_f
          ·
            let iX : Fin X.length := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt X.EqLength.symm⟩
            let jX : Fin (X.get iX).length := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt (X.get iX).EqLength.symm⟩
            have hL' : map f (cast htail2α (Y.get ⟨j.val, Nat.lt_of_lt_of_eq j.isLt Y.EqLength.symm⟩)) = map f ((X.get iX).get jX) := rfl
            refine Eq.trans hL' ?_
            erw [GetMap.eq.MapGet.fin (X := X) (f := f) (i := iX)]
            erw [GetMap.eq.MapGet.fin (X := X.get iX) (f := f) (i := jX)]
            rfl
        exact Eq.trans hL (congrArg (Stack (α := β) (shape := [m]) n) hstep)

@[path, comm]
private lemma ndarray
  [Zero α]
  [Zero β]
  {f : α → β}
-- given
  (h_f : f 0 = 0)
  (X : NDArray α s)
  (d : ℤ)
  (c : ℤ → ℤ → Bool) :
-- imply
  (X.masked_fill d c).map f = (X.map f).masked_fill d c := by
-- proof
  apply congrArg NDArray.mk
  funext k
  unfold NDArray.masked_fill NDArray.map
  dsimp only
  split_ifs with h
  · rfl
  · exact h_f
  · rfl


-- created on 2026-07-29
-- updated on 2026-12-20
