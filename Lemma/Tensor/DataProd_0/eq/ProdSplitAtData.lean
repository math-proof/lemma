import Lemma.Bool.EqCast.of.SEq
import Lemma.Vector.EqHeadSplitAt_0
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetProd.eq.ProdMapGet
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool Vector


/--
attribute generated:
- [path](?lemma=Tensor.DataProd_0.eq.ProdSplitAtData)
- [comm](?lemma=Tensor.ProdSplitAtData.eq.DataProd_0)
-/
@[path, comm]
private lemma main
  [Mul α] [One α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  (X.prod 0).data = (X.data.splitAt 1).prod := by
-- proof
  unfold Tensor.prod
  simp
  apply EqCast.of.SEq
  apply SEq.of.All_EqGetS.Eq.fin (by simp)
  intro t
  have h_t := t.isLt
  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨t, by grind⟩) (by grind)]
  simp
  rw [Head.eq.Get_0.fin]
  erw [GetMap.eq.UFnGet.fin]
  erw [GetProd.eq.ProdMapGet.fin]
  erw [GetProd.eq.ProdMapGet.fin]
  simp
  congr 1
  congr 1
  congr 1
  apply EqHeadSplitAt_0

@[path, comm]
private lemma ndarray
  [Mul α] [One α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  (X.prod 0).data = (List.ofFn (Function.splitAt X.data 1)).prod := by
-- proof
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.prod.go k f = (List.ofFn f).prod := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.prod.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.prod.go.eq_2, List.ofFn_succ, List.prod_cons, ih]
      congr 2
  funext i
  rw [NDArray.prod.eq_1]
  simp only [List.length_cons, Nat.zero_lt_succ, dite_eq_left]
  cases Decidable.em (((n :: s).drop (0 + 1)).prod = 0) with
  | inl hs =>
    have hp0 : ((n :: s).eraseIdx 0).prod = 0 := by
      have he : (n :: s).eraseIdx 0 = (n :: s).drop (0 + 1) := rfl
      rwa [he]
    rw [dite_eq_left hs]
    exact Fin.elim0 (hp0 ▸ i)
  | inr hs =>
    rw [dite_eq_right hs]
    rw [hgo]
    have hprod_apply {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
      rows.prod j = (rows.map (· j)).prod := by
      induction rows with
      | nil => rfl
      | cons row rows ih =>
        simp only [List.prod_cons, Pi.mul_apply, List.map_cons,
          List.prod_cons, ih]
    erw [hprod_apply]
    simp only [List.map_ofFn, Function.comp_def]
    apply congrArg List.prod
    apply List.ext_getElem
    · simp
    ·
      intro k hk₁ hk₂
      simp only [List.length_ofFn] at hk₁ hk₂
      simp only [List.getElem_ofFn]
      apply congrArg X.data
      apply Fin.ext
      simp only [Fin.val_cast, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, List.getElem_cons_zero]
      have hi : (i : ℕ) < s.prod := i.isLt
      rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
      simp [Nat.mul_comm, Nat.add_comm]


-- created on 2026-09-06
-- updated on 2026-12-28
