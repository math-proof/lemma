import Lemma.Tensor.EqTensordot_0'0
import Lemma.Tensor.EqEinsum_0'0
import Lemma.Tensor.EqMul_0'0
import Instance.LinearAlgebra.Matrix.Matmul
open Tensor Vector


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Tensor α s) :
-- imply
  X ⬝ᵥ (0 : Tensor α s') = 0 := by
-- proof
  cases s with
  | nil =>
    show X.einsum (0 : Tensor α s') = _
    unfold Tensor.einsum
    rw [dite_eq_left (by simp)]
    rw [Tensor.EqMul_0'0.left _]
    exact Tensor.EqCast_0'0.of.Eq (by simp [Tensor.matmul_shape])
  | cons n s₁ =>
    cases s₁ with
    | nil =>
      show X.einsum (0 : Tensor α s') = _
      unfold Tensor.einsum
      cases s' with
      | nil =>
        rw [dite_eq_right (by simp), dite_eq_left (by simp)]
        let i : Fin [].prod := ⟨0, by simp⟩
        have hdata : X * (0 : Tensor α []).data[i] = 0 := by
          rw [Tensor.EqData0'0, Vector.EqGet0_0]
          exact Tensor.EqMul_0'0.right X
        refine Eq.trans (congrArg (fun t => cast _ t) hdata) ?_
        exact Tensor.EqCast_0'0.of.Eq (by simp [Tensor.matmul_shape])
      | cons n' s₂ =>
        cases s₂ with
        | nil =>
          rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
          let nn := n ⊔ n'
          let Xr0 : Tensor α [nn] := X.resize ⟨0, by simp⟩ nn
          let Yr0 : Tensor α [nn] := (0 : Tensor α [n']).resize ⟨0, by simp⟩ nn
          have hm : Xr0 * Yr0 = 0 :=
            (congrArg (fun y : Tensor α [nn] => Xr0 * y)
              (Tensor.Resize0.eq.Zero (s := [n']) ⟨0, by simp⟩ nn)).trans
              Nat.EqMul_0'0
          refine Eq.trans (congrArg (fun p : Tensor α [nn] => p.sum) hm) ?_
          exact EqSum0_0 [nn] 0
        | cons kk0 rest =>
          exact X.EqEinsum_0'0 n'
    | cons a b =>
      cases s' with
      | nil =>
        have h2 : 2 ≤ (n :: a :: b).length := by simp
        show X.einsum (0 : Tensor α []) = _
        unfold Tensor.einsum
        rw [dite_eq_right (by omega), dite_eq_left (by simp)]
        let i : Fin [].prod := ⟨0, by simp⟩
        have hdata : X * (0 : Tensor α []).data[i] = 0 := by
          rw [Tensor.EqData0'0, Vector.EqGet0_0]
          exact Tensor.EqMul_0'0.right X
        have hs : (n :: a :: b) = Tensor.matmul_shape (n :: a :: b) [] := by
          unfold Tensor.matmul_shape
          rw [dite_eq_right (by omega), dite_eq_left (by simp)]
        refine Eq.trans (congrArg (fun t => cast _ t) hdata) ?_
        exact Tensor.EqCast_0'0.of.Eq hs
      | cons n' s₂ =>
        cases s₂ with
        | nil =>
          let s : List ℕ := n :: a :: b
          have h2 : 2 ≤ s.length := by
            change 2 ≤ (n :: a :: b).length
            simp
          show X.einsum (0 : Tensor α [n']) = _
          unfold Tensor.einsum
          rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_right (by simp),
            dite_eq_left (by simp)]
          simp (config := { zeta := true }) only []
          let bs := s.take (s.length - 2)
          let k := s[s.length - 2]
          let nn := s[s.length - 1] ⊔ n'
          let X0 : Tensor α (bs ++ [k, s[s.length - 1]]) :=
            cast (by rwa [List.EqAppendTake__ListGet.of.GeLength_2]) X
          let Xr : Tensor α (bs ++ [k, nn]) :=
            cast (congrArg (Tensor α) (by simp))
              (X0.resize ⟨bs.length + 1, by grind⟩ nn)
          let Yt : Tensor α (bs ++ [nn, 1]) :=
            ((0 : Tensor α [n']).resize ⟨0, by grind⟩ nn).reshape
              (bs ++ [nn, 1]) (by simp)
          have hY : Yt = 0 := by
            simp only [Yt]
            rw [Tensor.Resize0.eq.Zero]
            exact Reshape0.eq.Zero (by simp)
          have hb : Xr.bmm Yt = 0 :=
            (congrArg (fun Y => Xr.bmm Y) hY).trans Xr.EqBmm_0'0
          let or : Fin (bs ++ [k, 1]).length :=
            ⟨s.length - 1, by simp [bs]; omega⟩
          have hi : 0 < (bs ++ [k, 1])[or] := by
            have hlen : bs.length = s.length - 2 := by
              simp [bs, List.length_take]
            have ho : (↑or : ℕ) = s.length - 1 := rfl
            have hle : bs.length ≤ (↑or : ℕ) := by omega
            have hidx : (↑or : ℕ) = bs.length + 1 := by omega
            have h : (bs ++ [k, 1])[or] = 1 := by
              show (bs ++ [k, 1])[(↑or : ℕ)] = 1
              simp [hidx, List.getElem_append_right]
            simp [h]
          let i : Fin (bs ++ [k, 1])[or] := ⟨0, hi⟩
          have hp : (bs ++ [k, 1]).eraseIdx (s.length - 1) =
              Tensor.matmul_shape s [n'] := by
            unfold Tensor.matmul_shape
            rw [dite_eq_right (by simp [s]), dite_eq_right (by simp), dite_eq_right (by simp [s]),
              dite_eq_left (by simp)]
            simp [bs, k]
            rw [List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp [s])]
            simp [List.EraseIdx.eq.Append_Drop_Add_1]
            simp [show s.length - 1 - (s.length - 2) = 1 by omega]
            simp [show s.length - 2 + 1 = s.length - 1 by omega]
            rw [List.DropLast.eq.Take_SubLength_1]
          have hz : cast (congrArg (Tensor α) hp) ((Xr.bmm Yt).select or i) = 0 :=
            (congrArg (fun Z => cast (congrArg (Tensor α) hp) (Z.select or i)) hb).trans
              ((congrArg (fun t => cast (congrArg (Tensor α) hp) t)
                  (Select0.eq.Zero (o := or) i)).trans
                (Tensor.EqCast_0'0.of.Eq hp))
          convert hz
          ·
            simp (config := { zeta := true }) only [Yt, bs]
            rfl
        | cons n2 kk0 =>
          let s : List ℕ := n :: a :: b
          let s' : List ℕ := n' :: n2 :: kk0
          have h2 : 2 ≤ s.length := by
            change 2 ≤ (n :: a :: b).length
            simp
          have h2' : 2 ≤ s'.length := by
            change 2 ≤ (n' :: n2 :: kk0).length
            simp
          show X.einsum (0 : Tensor α s') = _
          unfold Tensor.einsum
          rw [dite_eq_right (by simp), dite_eq_right (by simp [s']), dite_eq_right (by simp),
            dite_eq_right (by simp [s'])]
          simp (config := { zeta := true }) only []
          let bs := s.take (s.length - 2)
          let bs' := s'.take (s'.length - 2)
          let m := s[s.length - 2]
          let nn := s[s.length - 1]
          let n2 := s'[s'.length - 2]
          let kk := s'[s'.length - 1]
          have hs1 : s' = bs' ++ [n2, kk] := by
            rwa [List.EqAppendTake__ListGet.of.GeLength_2]
          let d : Fin (bs' ++ [n2, kk]).length := ⟨bs'.length, by grind⟩
          have hs2 :
            (bs' ++ [n2, kk]).set d (nn ⊔ n2) = bs' ++ [nn ⊔ n2, kk] := by
            rw [List.SetAppend.eq.Append_Set.of.LeLength (Nat.le_refl _)
                [n2, kk] (nn ⊔ n2)]
            have hsub : (bs'.length - bs'.length) = 0 := by omega
            rw [hsub, List.Set_0.eq.Cons_Tail.of.GtLength_0 (by simp)]
            simp
          let X0 : Tensor α (bs ++ [m, nn]) :=
            cast (by rwa [List.EqAppendTake__ListGet.of.GeLength_2]) X
          let Xr : Tensor α (bs ++ [m, nn ⊔ n2]) :=
            cast (congrArg (Tensor α) (by simp))
              (X0.resize ⟨bs.length + 1, by grind⟩ (nn ⊔ n2))
          let Yt : Tensor α (bs' ++ [nn ⊔ n2, kk]) :=
            cast (congrArg (Tensor α) hs2)
              ((cast (congrArg (Tensor α) hs1) (0 : Tensor α s')).resize
                d (nn ⊔ n2))
          have hY : Yt = 0 :=
            Cast_ResizeCast_0.eq.Zero (d := d) (n := nn ⊔ n2)
              (congrArg (Tensor α) hs1) hs1
              (congrArg (Tensor α) hs2) hs2
          have htd : Xr.tensordot Yt = 0 :=
            (congrArg (fun Y => Xr.tensordot Y) hY).trans Xr.EqTensordot_0'0
          refine Eq.trans (congrArg (fun Z => cast _ Z) htd) ?_
          exact Tensor.EqCast_0'0.of.Eq (by rfl)

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : NDArray α s) :
-- imply
  X ⬝ᵥ (0 : NDArray α s') = 0 := by
-- proof
  cases s with
  | nil =>
    show X.einsum (0 : NDArray α s') = _
    unfold NDArray.einsum
    rw [dite_eq_left (by simp)]
    rw [Tensor.EqMul_0'0.ndarray_left _]
    exact Tensor.EqCast_0'0.of.Eq.ndarray (by simp [Tensor.matmul_shape])
  | cons n s₁ =>
    cases s₁ with
    | nil =>
      show X.einsum (0 : NDArray α s') = _
      unfold NDArray.einsum
      cases s' with
      | nil =>
        rw [dite_eq_right (by simp), dite_eq_left (by simp)]
        let i : Fin [].prod := ⟨0, by simp⟩
        have hdata : X * (0 : NDArray α []).data[i] = 0 := by
          change X * (0 : α) = 0
          exact Tensor.EqMul_0'0.ndarray_right X
        refine Eq.trans (congrArg (fun t => cast _ t) hdata) ?_
        exact Tensor.EqCast_0'0.of.Eq.ndarray (by simp [Tensor.matmul_shape])
      | cons n' s₂ =>
        cases s₂ with
        | nil =>
          rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_left (by simp)]
          let nn := n ⊔ n'
          let Xr0 : NDArray α [nn] := X.resize ⟨0, by simp⟩ nn
          let Yr0 : NDArray α [nn] := (0 : NDArray α [n']).resize ⟨0, by simp⟩ nn
          have hYr : Yr0 = 0 :=
            Tensor.Resize0.eq.Zero.ndarray (s := [n']) ⟨0, by simp⟩ nn
          have hmul0 : Xr0 * (0 : NDArray α [nn]) = 0 := by
            apply ndarray_data_injective
            funext i
            exact mul_zero (Xr0.data i)
          have hm : Xr0 * Yr0 = 0 :=
            (congrArg (fun y : NDArray α [nn] => Xr0 * y) hYr).trans hmul0
          refine Eq.trans (congrArg (fun p : NDArray α [nn] => p.sum) hm) ?_
          exact EqSum0_0.ndarray [nn] 0
        | cons kk0 rest =>
          exact EqEinsum_0'0.ndarray X n'
    | cons a b =>
      cases s' with
      | nil =>
        have h2 : 2 ≤ (n :: a :: b).length := by simp
        show X.einsum (0 : NDArray α []) = _
        unfold NDArray.einsum
        rw [dite_eq_right (by omega), dite_eq_left (by simp)]
        let i : Fin [].prod := ⟨0, by simp⟩
        have hdata : X * (0 : NDArray α []).data[i] = 0 := by
          change X * (0 : α) = 0
          exact Tensor.EqMul_0'0.ndarray_right X
        have hs : (n :: a :: b) = Tensor.matmul_shape (n :: a :: b) [] := by
          unfold Tensor.matmul_shape
          rw [dite_eq_right (by omega), dite_eq_left (by simp)]
        refine Eq.trans (congrArg (fun t => cast _ t) hdata) ?_
        exact Tensor.EqCast_0'0.of.Eq.ndarray hs
      | cons n' s₂ =>
        cases s₂ with
        | nil =>
          let s : List ℕ := n :: a :: b
          have h2 : 2 ≤ s.length := by
            change 2 ≤ (n :: a :: b).length
            simp
          show X.einsum (0 : NDArray α [n']) = _
          unfold NDArray.einsum
          rw [dite_eq_right (by simp), dite_eq_right (by simp), dite_eq_right (by simp),
            dite_eq_left (by simp)]
          simp (config := { zeta := true }) only []
          let bs := s.take (s.length - 2)
          let k := s[s.length - 2]
          let nn := s[s.length - 1] ⊔ n'
          let X0 : NDArray α (bs ++ [k, s[s.length - 1]]) :=
            cast (by rwa [List.EqAppendTake__ListGet.of.GeLength_2]) X
          let Xr : NDArray α (bs ++ [k, nn]) :=
            cast (congrArg (NDArray α) (by simp))
              (X0.resize ⟨bs.length + 1, by grind⟩ nn)
          let Yt : NDArray α (bs ++ [nn, 1]) :=
            ((0 : NDArray α [n']).resize ⟨0, by grind⟩ nn).reshape
              (bs ++ [nn, 1]) (by simp)
          have hY : Yt = 0 := by
            simp only [Yt]
            rw [Tensor.Resize0.eq.Zero.ndarray]
            exact Reshape0.eq.Zero.ndarray (by simp)
          have hb : Xr.bmm Yt = 0 :=
            (congrArg (fun Y => Xr.bmm Y) hY).trans (EqBmm_0'0.ndarray Xr)
          let or : Fin (bs ++ [k, 1]).length :=
            ⟨s.length - 1, by simp [bs]; omega⟩
          have hi : 0 < (bs ++ [k, 1])[or] := by
            have hlen : bs.length = s.length - 2 := by
              simp [bs, List.length_take]
            have ho : (↑or : ℕ) = s.length - 1 := rfl
            have hle : bs.length ≤ (↑or : ℕ) := by omega
            have hidx : (↑or : ℕ) = bs.length + 1 := by omega
            have h : (bs ++ [k, 1])[or] = 1 := by
              show (bs ++ [k, 1])[(↑or : ℕ)] = 1
              simp [hidx, List.getElem_append_right]
            simp [h]
          let i : Fin (bs ++ [k, 1])[or] := ⟨0, hi⟩
          have hp : (bs ++ [k, 1]).eraseIdx (s.length - 1) =
              Tensor.matmul_shape s [n'] := by
            unfold Tensor.matmul_shape
            rw [dite_eq_right (by simp [s]), dite_eq_right (by simp), dite_eq_right (by simp [s]),
              dite_eq_left (by simp)]
            simp [bs, k]
            rw [List.EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by simp [s])]
            simp [List.EraseIdx.eq.Append_Drop_Add_1]
            simp [show s.length - 1 - (s.length - 2) = 1 by omega]
            simp [show s.length - 2 + 1 = s.length - 1 by omega]
            rw [List.DropLast.eq.Take_SubLength_1]
          have hz : cast (congrArg (NDArray α) hp) ((Xr.bmm Yt).select or i) = 0 :=
            (congrArg (fun Z => cast (congrArg (NDArray α) hp) (Z.select or i)) hb).trans
              ((congrArg (fun t => cast (congrArg (NDArray α) hp) t)
                  (Select0.eq.Zero.ndarray (o := or) i)).trans
                (Tensor.EqCast_0'0.of.Eq.ndarray hp))
          convert hz
          ·
            simp (config := { zeta := true }) only [Yt, bs]
            rfl
        | cons n2 kk0 =>
          let s : List ℕ := n :: a :: b
          let s' : List ℕ := n' :: n2 :: kk0
          have h2 : 2 ≤ s.length := by
            change 2 ≤ (n :: a :: b).length
            simp
          have h2' : 2 ≤ s'.length := by
            change 2 ≤ (n' :: n2 :: kk0).length
            simp
          show X.einsum (0 : NDArray α s') = _
          unfold NDArray.einsum
          rw [dite_eq_right (by simp), dite_eq_right (by simp [s']), dite_eq_right (by simp),
            dite_eq_right (by simp [s'])]
          simp (config := { zeta := true }) only []
          let bs := s.take (s.length - 2)
          let bs' := s'.take (s'.length - 2)
          let m := s[s.length - 2]
          let nn := s[s.length - 1]
          let n2 := s'[s'.length - 2]
          let kk := s'[s'.length - 1]
          have hs1 : s' = bs' ++ [n2, kk] := by
            rwa [List.EqAppendTake__ListGet.of.GeLength_2]
          let d : Fin (bs' ++ [n2, kk]).length := ⟨bs'.length, by grind⟩
          have hs2 :
            (bs' ++ [n2, kk]).set d (nn ⊔ n2) = bs' ++ [nn ⊔ n2, kk] := by
            rw [List.SetAppend.eq.Append_Set.of.LeLength (Nat.le_refl _)
                [n2, kk] (nn ⊔ n2)]
            have hsub : (bs'.length - bs'.length) = 0 := by omega
            rw [hsub, List.Set_0.eq.Cons_Tail.of.GtLength_0 (by simp)]
            simp
          let X0 : NDArray α (bs ++ [m, nn]) :=
            cast (by rwa [List.EqAppendTake__ListGet.of.GeLength_2]) X
          let Xr : NDArray α (bs ++ [m, nn ⊔ n2]) :=
            cast (congrArg (NDArray α) (by simp))
              (X0.resize ⟨bs.length + 1, by grind⟩ (nn ⊔ n2))
          let Yt : NDArray α (bs' ++ [nn ⊔ n2, kk]) :=
            cast (congrArg (NDArray α) hs2)
              ((cast (congrArg (NDArray α) hs1) (0 : NDArray α s')).resize
                d (nn ⊔ n2))
          have hY : Yt = 0 :=
            Cast_ResizeCast_0.eq.Zero.ndarray (d := d) (n := nn ⊔ n2)
              (congrArg (NDArray α) hs1) hs1
              (congrArg (NDArray α) hs2) hs2
          have htd : Xr.tensordot Yt = 0 :=
            (congrArg (fun Y => Xr.tensordot Y) hY).trans (EqTensordot_0'0.ndarray Xr)
          refine Eq.trans (congrArg (fun Z => cast _ Z) htd) ?_
          exact Tensor.EqCast_0'0.of.Eq.ndarray (by rfl)


-- created on 2026-09-10
-- updated on 2026-12-24
