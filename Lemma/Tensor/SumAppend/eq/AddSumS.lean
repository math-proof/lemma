import Lemma.List.TakeCons.eq.Cons_Take
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.GetAppend.eq.Get.of.Lt
import Lemma.Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.SumAppend.eq.AddSumS
open Bool List Nat Tensor Vector


@[path]
private lemma main
  [AddMonoid α]
-- given
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s)) :
-- imply
  let lhs : Tensor α s := A.sum 0
  let rhs : Tensor α s := B.sum 0
  (Tensor.vstack A B).sum 0 = lhs + rhs := by
-- proof
  apply Eq.of.EqDataS
  erw [DataAdd.eq.AddDataS]
  simp [DataSum_0.eq.SumSplitAtData]
  rw [DataAppend.eq.Cast_AppendDataS]
  erw [AddSumS.eq.SumAppend]
  congr 1
  ·
    simp
  ·
    apply HEq.of.SEq
    apply SEq.of.All_EqGetS.Eq.fin (by simp)
    intro i
    have h_i := i.isLt
    ext j
    rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
    rw [GetCast.eq.Get.of.Eq.fin (by grind)]
    simp
    if h_in : i < n then
      erw [GetAppend.eq.Get.of.Lt.fin (AddMul.lt.Mul.of.Lt.Lt h_in j.isLt)]
      erw [GetAppend.eq.Get.of.Lt.fin (by simpa using h_in)]
      erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
      simp
      rfl
    else
      have hn : n ≤ i := by omega
      have h_ge := Nat.le_trans (Nat.mul_le_mul_right s.prod hn) (Nat.le_add_right _ j)
      have h_lt : i * s.prod + j < n * s.prod + (m :: s).prod := by
        apply lt_of_lt_of_eq (AddMul.lt.Mul.of.Lt (by simpa [TakeCons.eq.Cons_Take] using h_i) j)
        exact Nat.add_mul n m s.prod
      erw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin h_ge h_lt]
      erw [GetAppend.eq.Get_Sub.of.Lt_Add.Ge.fin (by simp; omega)]
      erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
      simp
      congr
      have h_le := Nat.mul_le_mul_right s.prod hn
      calc
        _ = j + (↑i * s.prod - n * s.prod) := by grind
        _ = (i - n) * s.prod + j := by grind

@[path]
private lemma ndarray
  [AddMonoid α]
-- given
  (A : NDArray α (n :: s))
  (B : NDArray α (m :: s)) :
-- imply
  let lhs : NDArray α s := A.sum 0
  let rhs : NDArray α s := B.sum 0
  (NDArray.vstack A B).sum 0 = lhs + rhs := by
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
  have hidx_lt : ∀ {k : ℕ} (i : Fin s.prod) (a : Fin k),
      a.val * s.prod + i.val < (k :: s).prod := by
    intro k i a
    have ha := a.isLt
    have hi := i.isLt
    simp only [List.prod_cons]
    nlinarith [Nat.zero_lt_of_lt ha, Nat.zero_lt_of_lt hi]
  have hsum_data : ∀ (k : ℕ) (X : NDArray α (k :: s)) (i : Fin s.prod),
      (X.sum 0).data (Fin.cast (by simp) i) =
        (List.ofFn (fun a : Fin k => X.data ⟨a.val * s.prod + i.val,
          hidx_lt i a⟩)).sum := by
    intro k X i
    rw [NDArray.sum.eq_1]
    simp only [List.length_cons, Nat.zero_lt_succ, dite_eq_left]
    cases Decidable.em (List.prod ((k :: s).drop (0 + 1)) = 0) with
    | inl hs =>
      exact Fin.elim0 ((show s.prod = 0 by simpa using hs) ▸ i)
    | inr hs =>
      rw [dite_eq_right hs, hgo]
      have hi : i.val < s.prod := i.isLt
      apply congrArg List.sum
      apply congrArg List.ofFn
      funext a
      apply congrArg X.data
      apply Fin.ext
      simp only [Fin.val_cast, Nat.zero_add, List.drop_succ_cons,
        List.drop_zero, List.getElem_cons_zero]
      rw [Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
      simp [Nat.add_comm]
  apply congrArg NDArray.mk
  funext i
  have hi : i.val < s.prod := by simpa using i.isLt
  let j : Fin s.prod := ⟨i.val, hi⟩
  change ((NDArray.vstack A B).sum 0).data (Fin.cast (by simp) j) =
    (A.sum 0).data (Fin.cast (by simp) j) + (B.sum 0).data (Fin.cast (by simp) j)
  rw [hsum_data, hsum_data, hsum_data]
  rw [← List.sum_append]
  let vidx {k : ℕ} (a : Fin k) : Fin ((k :: s).prod) :=
    ⟨a.val * s.prod + j.val, hidx_lt j a⟩
  have hprod : (n :: s).prod + (m :: s).prod = ((n + m) :: s).prod := by
    simp only [List.prod_cons]
    rw [Nat.add_mul]
  have cast_fin_apply : ∀ {a b : ℕ} (h : a = b) (f : Fin a → α) (i : Fin b),
      cast (congrArg (fun q => Fin q → α) h) f i = f[(Fin.cast h.symm i)] := by
    intro a b h f i
    subst b
    rfl
  have hofn : List.ofFn (fun a : Fin (n + m) =>
      (NDArray.vstack A B).data (vidx a)) =
      List.ofFn (fun a : Fin n => A.data (vidx a)) ++
      List.ofFn (fun b : Fin m => B.data (vidx b)) := by
    apply List.ext_getElem
    · simp
    ·
      intro k hk1 hk2
      simp only [List.length_ofFn] at hk1
      rw [List.getElem_append]
      split_ifs with hk
      ·
        simp only [List.length_ofFn] at hk
        simp only [List.getElem_ofFn]
        change (NDArray.vstack A B).data (vidx ⟨k, by omega⟩) = A.data (vidx ⟨k, hk⟩)
        have hidx : vidx ⟨k, by omega⟩ =
            Fin.cast hprod (Fin.castAdd (m :: s).prod (vidx ⟨k, hk⟩)) := by
          apply Fin.ext
          simp only [Fin.val_cast, Fin.val_castAdd, vidx]
        rw [hidx]
        unfold NDArray.vstack
        change cast (congrArg (fun q => Fin q → α) hprod) (A.data ++ B.data)
          (Fin.cast hprod (Fin.castAdd (m :: s).prod (vidx ⟨k, hk⟩))) = _
        rw [cast_fin_apply]
        change (A.data ++ B.data) (Fin.cast hprod.symm (Fin.cast hprod
          (Fin.castAdd (m :: s).prod (vidx ⟨k, hk⟩)))) = _
        have hcast : Fin.cast hprod.symm (Fin.cast hprod
            (Fin.castAdd (m :: s).prod (vidx ⟨k, hk⟩))) =
            Fin.castAdd (m :: s).prod (vidx ⟨k, hk⟩) := by
          apply Fin.ext
          rfl
        rw [hcast]
        exact Fin.append_left A.data B.data _
        exact hprod
      ·
        simp only [List.length_ofFn] at hk
        simp only [List.length_ofFn]
        simp only [List.getElem_ofFn]
        have hkn : n ≤ k := by omega
        change (NDArray.vstack A B).data (vidx ⟨k, by omega⟩) =
          B.data (vidx ⟨k - n, by omega⟩)
        have hsub : (k - n) * s.prod = k * s.prod - n * s.prod :=
          Nat.sub_mul k n s.prod
        have hidx : vidx ⟨k, by omega⟩ =
            Fin.cast hprod (Fin.natAdd (n :: s).prod (vidx ⟨k - n, by omega⟩)) := by
          apply Fin.ext
          change k * s.prod + j.val = n * s.prod + ((k - n) * s.prod + j.val)
          rw [hsub]
          have hkn' : n * s.prod ≤ k * s.prod := Nat.mul_le_mul_right s.prod hkn
          omega
        rw [hidx]
        unfold NDArray.vstack
        change cast (congrArg (fun q => Fin q → α) hprod) (A.data ++ B.data)
          (Fin.cast hprod (Fin.natAdd (n :: s).prod (vidx ⟨k - n, by omega⟩))) = _
        rw [cast_fin_apply]
        change (A.data ++ B.data) (Fin.cast hprod.symm (Fin.cast hprod
          (Fin.natAdd (n :: s).prod (vidx ⟨k - n, by omega⟩)))) = _
        have hcast : Fin.cast hprod.symm (Fin.cast hprod
            (Fin.natAdd (n :: s).prod (vidx ⟨k - n, by omega⟩))) =
            Fin.natAdd (n :: s).prod (vidx ⟨k - n, by omega⟩) := by
          apply Fin.ext
          rfl
        rw [hcast]
        exact Fin.append_right A.data B.data _
        exact hprod
  rw [hofn]


-- created on 2026-07-22
-- updated on 2026-12-14
