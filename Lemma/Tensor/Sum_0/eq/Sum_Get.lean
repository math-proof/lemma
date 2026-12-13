import Lemma.Fin.HEq.of.All_Eq.Eq
import Lemma.Tensor.DataSum.eq.Sum_Data
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Vector.Sum.eq.Sum_Get
open Fin Tensor Vector Set


/--
attribute generated:
- [path](?lemma=Tensor.Sum_0.eq.Sum_Get)
- [fin](?lemma=Tensor.Sum_0.eq.Sum_Get.fin)
-/
@[path, fin]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  X.sum 0 = ∑ i : Fin n, X[i] := by
-- proof
  apply Eq.of.EqDataS
  rw [DataSum_0.eq.SumSplitAtData]
  simp [GetElem.getElem]
  apply Eq.trans (Sum.eq.Sum_Get (X.data.splitAt 1))
  apply Eq.trans _ (Sum_Data.eq.DataSum Finset.univ (A := fun i : Fin n => X[i]))
  congr
  repeat simp
  apply HEq.of.All_Eq.Eq (by simp)
  intro i
  simp [GetElem.getElem, Tensor.get, Tensor.toVector]
  erw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by apply i.isLt) (by simp)]
  rfl

@[path]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  X.sum 0 = ∑ i : Fin n, X[i] := by
-- proof
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.sum.go k f = (List.ofFn f).sum := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, List.ofFn_succ, List.sum_cons, ih]
      congr 2
  apply congrArg NDArray.mk
  funext j
  have hprodS : List.prod ((n :: s).eraseIdx 0) = s.prod := by simp
  let jS : Fin s.prod := Fin.cast hprodS j
  if hs : s.prod = 0 then
    exact Fin.elim0 ((show List.prod ((n :: s).eraseIdx 0) = 0 by simpa using hs) ▸ j)
  else
    change (X.sum 0).data j = (∑ i : Fin n, X[i]).data jS
    rw [NDArray.sum.eq_1]
    rw [dite_eq_left (by simp : 0 < (n :: s).length)]
    dsimp only
    rw [dite_eq_right (by simpa using hs)]
    simp only [List.take_zero, List.prod_nil, List.drop_succ_cons,
      List.drop_zero, List.getElem_cons_zero]
    rw [hgo]
    have hsum_apply : ∀ (m : ℕ) {t : List ℕ} (j : Fin t.prod)
      (rows : Fin m → NDArray α t),
        (∑ i, rows i).data j = ∑ i, (rows i).data j := by
      intro m
      induction m with
      | zero =>
        intro t j rows
        simp
        rfl
      | succ m ih =>
        intro t j rows
        simp only [Fin.sum_univ_succ]
        change (rows 0).data j + (∑ i : Fin m, rows i.succ).data j =
          (rows 0).data j + ∑ i : Fin m, (rows i.succ).data j
        rw [ih j (fun i => rows i.succ)]
    have hrhs := hsum_apply n (t := s) jS (fun i : Fin n => X[i])
    calc
      _ = ∑ i : Fin n, X[i].data jS := by
        rw [Fin.sum_univ_def]
        rw [List.sum_ofFn]
        apply congrArg List.sum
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
        simp [Nat.mul_comm, Nat.add_comm]
      _ = (∑ i : Fin n, X[i]).data jS := hrhs.symm


-- created on 2025-07-13
-- updated on 2026-12-14
