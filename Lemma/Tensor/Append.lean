import Lemma.Bool.EqCast.of.SEq
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Fin.Any_Eq_AddMul.of.Lt_Mul
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.DataAppend.as.FlattenMap₂_CastS_SplitAtData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.EqHeadSplitAt_0
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetMap₂.eq.BFnGetS
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Bool Fin Tensor Vector


@[path]
private lemma main
-- given
  (A : Tensor α ([] ++ m :: s))
  (B : Tensor α ([] ++ n :: s)) :
-- imply
  let A' : Tensor α (m :: s) := A
  let B' : Tensor α (n :: s) := B
  A ++ B = Tensor.vstack A' B' := by
-- proof
  intro A' B'
  simp [A', B']
  apply Eq.of.EqDataS
  rw [DataAppend.eq.Cast_AppendDataS]
  apply Eq_Cast.of.SEq
  erw [DataAppend.eq.Cast_FlattenMap₂_CastS_SplitAtData]
  apply SEqCast.of.SEq.Eq (by grind)
  apply SEq.of.All_EqGetS.Eq.fin (by grind)
  intro t
  simp
  have h_t := t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
  erw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  fin_cases q
  erw [GetMap₂.eq.BFnGetS.fin]
  simp [h_qr]
  congr <;>
    apply EqHeadSplitAt_0

@[path]
private lemma ndarray
-- given
  (A : NDArray α ([] ++ m :: s))
  (B : NDArray α ([] ++ n :: s)) :
-- imply
  let A' : NDArray α (m :: s) := A
  let B' : NDArray α (n :: s) := B
  A ++ B = NDArray.vstack A' B' := by
-- proof
  intro A' B'
  simp [A', B']
  apply congrArg NDArray.mk
  funext i
  have hcast_apply {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
    cast (congrArg (fun k => Fin k → α) h) f j = f (Fin.cast h.symm j) := by
    subst q
    rfl
  have hA : (m :: s).prod = m * s.prod := rfl
  have hB : (n :: s).prod = n * s.prod := rfl
  have hRows : m * s.prod + n * s.prod = (m + n) * s.prod := by rw [Nat.add_mul]
  have hOut : 1 * ((m + n) * s.prod) = ([] ++ (m + n) :: s).prod := by
    simp [List.prod_cons, Nat.add_mul]
  have hV : (m :: s).prod + (n :: s).prod = ([] ++ (m + n) :: s).prod := by
    simp [List.prod_cons, Nat.right_distrib]
  simp only [HAppend.hAppend]
  change cast (congrArg (fun k => Fin k → α) hOut)
    (Function.flatten (m := 1) (n := (m + n) * s.prod) fun r : Fin 1 =>
      cast (congrArg (fun k => Fin k → α) hRows)
        (Fin.append
          (cast (congrArg (fun k => Fin k → α) hA)
            (Function.splitAt (s := [] ++ m :: s) A.data 0 r))
          (cast (congrArg (fun k => Fin k → α) hB)
            (Function.splitAt (s := [] ++ n :: s) B.data 0 r)))) i =
    cast (congrArg (fun k => Fin k → α) hV) (Fin.append A.data B.data) i
  rw [hcast_apply hOut, hcast_apply hV]
  generalize hji : Fin.cast hOut.symm i = j
  let p := finProdFinEquiv.symm j
  let r := p.1
  let k := p.2
  have hsym : p = (r, k) := Prod.ext rfl rfl
  have hr : r = 0 := Subsingleton.elim _ _
  have hj : finProdFinEquiv (r, k) = j := by
    rw [← hsym]
    exact finProdFinEquiv.apply_symm_apply j
  have hki : (k.val : ℕ) = (Fin.cast hV.symm i).val := by
    apply Eq.trans (b := j.val)
    ·
      rw [← hj]
      simp [finProdFinEquiv, hr]
    ·
      rw [← hji]
      exact Fin.val_cast _ _
  unfold Function.flatten
  rw [← hj]
  simp only [finProdFinEquiv, hr, Equiv.symm_apply_apply]
  unfold Function.splitAt
  simp only [List.drop_zero, List.nil_append]
  rw [hcast_apply hRows]
  if hk : k.val < m * s.prod then
    have hk' : k.val < (m :: s).prod := by simpa [hA] using hk
    let kA : Fin (m :: s).prod := ⟨k.val, hk'⟩
    have hk_rows : Fin.cast hRows.symm k = Fin.castAdd (n * s.prod) (kA.cast hA) := by
      apply Fin.ext
      rfl
    rw [hk_rows, Fin.append_left]
    change A.data kA = _
    have hiA : Fin.castAdd (n :: s).prod kA = Fin.cast hV.symm i := by
      apply Fin.ext
      exact hki
    rw [← hiA, Fin.append_left]
  else
    have hk_ge : m * s.prod ≤ k.val := Nat.le_of_not_gt hk
    have hk' : k.val - m * s.prod < (n :: s).prod := by
      rw [hB]
      omega
    let kB : Fin (n :: s).prod := ⟨k.val - m * s.prod, hk'⟩
    have hk_rows : Fin.cast hRows.symm k = Fin.natAdd (m * s.prod) (kB.cast hB) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_cast, kB]
      omega
    rw [hk_rows, Fin.append_right]
    change B.data kB = _
    have hiB : Fin.natAdd (m :: s).prod kB = Fin.cast hV.symm i := by
      apply Fin.ext
      simp only [Fin.val_natAdd, Fin.val_cast, kB]
      have hki' : k.val = i.val := hki
      omega
    rw [← hiB, Fin.append_right]


-- created on 2026-06-11
-- updated on 2026-12-12
