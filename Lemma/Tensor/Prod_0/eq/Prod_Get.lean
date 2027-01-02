import Lemma.Vector.HEq.All_Eq.Eq
import Lemma.Tensor.DataProd.eq.Prod_Data
import Lemma.Tensor.DataProd_0.eq.ProdSplitAtData
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.Prod.eq.Prod_Get
import Def.Tensor.Tensor_EraseIdx.Nat
open Fin Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.Prod_0.eq.Prod_Get)
- [fin](?lemma=Tensor.Prod_0.eq.Prod_Get.fin)
- [comm](?lemma=Tensor.Prod_Get.eq.Prod_0)
- [fin.comm](?lemma=Tensor.Prod_Get.eq.Prod_0.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [CommMonoid α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.prod 0 = ∏ i : Fin n, X[i] := by
-- proof
  apply Eq.of.EqDataS
  rw [DataProd_0.eq.ProdSplitAtData]
  simp [GetElem.getElem]
  apply Eq.trans (Prod.eq.Prod_Get (X.data.splitAt 1))
  apply Eq.trans _ (Prod_Data.eq.DataProd Finset.univ (A := fun i : Fin n => X[i]))
  congr
  repeat simp
  apply HEq.All_Eq.Eq (by simp)
  intro i
  simp [GetElem.getElem, Tensor.get, Tensor.toVector]
  erw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by apply i.isLt) (by simp)]
  rfl

@[path]
private lemma ndarray
  [CommMonoid α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.prod 0 = ∏ i : Fin n, X[i] := by
-- proof
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.prod.go k f = (List.ofFn f).prod := by
    intro k
    induction k with
    | zero => intro f; rfl
    | succ k ih =>
      intro f
      simp only [NDArray.prod.go, List.ofFn_succ, List.prod_cons]
      rw [ih]
      congr 2
  apply congrArg NDArray.mk
  funext j
  have hprodS : List.prod ((n :: s).eraseIdx 0) = s.prod := by simp
  let jS : Fin s.prod := Fin.cast hprodS j
  if hs : s.prod = 0 then
    exact Fin.elim0 ((show List.prod ((n :: s).eraseIdx 0) = 0 by simpa using hs) ▸ j)
  else
    change (X.prod 0).data j = (∏ i : Fin n, X[i]).data jS
    simp only [NDArray.prod, dite_eq_left (by simp : 0 < (n :: s).length)]
    rw [dite_eq_right (by simpa using hs)]
    simp only [List.take_zero, List.prod_nil, List.drop_succ_cons,
      List.drop_zero, List.getElem_cons_zero]
    rw [hgo]
    have hprod_apply : ∀ (m : ℕ) {t : List ℕ} (j : Fin t.prod)
      (rows : Fin m → NDArray α t),
        (∏ i, rows i).data j = ∏ i, (rows i).data j := by
      intro m
      induction m with
      | zero =>
        intro t j rows
        simp
        rfl
      | succ m ih =>
        intro t j rows
        simp only [Fin.prod_univ_succ]
        change (rows 0).data j * (∏ i : Fin m, rows i.succ).data j =
          (rows 0).data j * ∏ i : Fin m, (rows i.succ).data j
        rw [ih j (fun i => rows i.succ)]
    have hrhs := hprod_apply n (t := s) jS (fun i : Fin n => X[i])
    calc
      _ = ∏ i : Fin n, X[i].data jS := by
        rw [Fin.prod_univ_def]
        rw [List.prod_ofFn]
        apply congrArg List.prod
        congr 1
        funext i
        change X.data _ = (X.get i).data jS
        simp only [NDArray.get]
        apply congrArg X.data
        apply Fin.ext
        have hj : j.val < s.prod := by simpa [hprodS] using j.isLt
        have hdiv : j.val / s.prod = 0 := Nat.div_eq_of_lt hj
        change j.val / s.prod * (n * s.prod) + i.val * s.prod + j.val % s.prod =
          i.val * s.prod + j.val
        rw [hdiv, Nat.mod_eq_of_lt hj]
        simp [Nat.add_comm]
      _ = (∏ i : Fin n, X[i]).data jS := hrhs.symm


-- created on 2026-09-06
-- updated on 2026-12-15
