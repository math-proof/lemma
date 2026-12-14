import Lemma.Bool.SEq.is.EqCast.of.Eq
import Def.Data.Tensor.Reshape
import Instance.LinearAlgebra.Matrix.Matmul
import Def.Data.Tensor.Bmm
open Bool List Fin
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.SelectBmm.of.GeLength_2)
- [cast](?lemma=Tensor.Einsum.as.SelectBmm.of.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (X : Tensor α s)
  (Y : Tensor α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : Tensor α (batch_size ++ [k, n]) := cast (by rw [EqAppendTake__ListGet.of.GeLength_2 h_s]) X
  let X' : Tensor α (batch_size ++ [k, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : Tensor α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
  let Y' := Y'.reshape (batch_size ++ [n ⊔ n', 1]) (by simp)
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩ := by
-- proof
  unfold Tensor.einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    split_ifs with h h h h h
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      simp
    ·
      simp at h
  ·
    congr
    simp [Tensor.matmul_shape]
    simp [show s ≠ [] by grind]
    simp [show s.length ≠ 1 by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 1 - (s.length - 2) = 1 by omega]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [DropLast.eq.Take_SubLength_1]

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (X : NDArray α s)
  (Y : NDArray α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : NDArray α (batch_size ++ [k, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let X' : NDArray α (batch_size ++ [k, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : NDArray α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
  let Y' := Y'.reshape (batch_size ++ [n ⊔ n', 1]) (by simp)
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩ := by
-- proof
  let toT {s : List ℕ} (X : NDArray α s) : Tensor α s := ⟨List.Vector.ofFn X.data⟩
  let toN {s : List ℕ} (t : Tensor α s) : NDArray α s := ⟨fun i => t.data.get i⟩
  have toT_toN {s : List ℕ} (t : Tensor α s) : toT (toN t) = t := by
    cases t
    simp [toT, toN, List.Vector.ofFn_get]
  have toN_toT {s : List ℕ} (X : NDArray α s) : toN (toT X) = X := by
    cases X
    refine congrArg NDArray.mk ?_
    funext i
    simp [toT, List.Vector.get_ofFn]
  have cast_irrel {β γ : Sort _} (h1 h2 : β = γ) (a : β) : cast h1 a = cast h2 a := by
    cases h1
    cases h2
    rfl
  have cast_toT {s s' : List ℕ} (h : s = s') (hc : NDArray α s = NDArray α s') (X : NDArray α s) :
    toT (cast hc X) = cast (congrArg (Tensor α) h) (toT X) := by
    rw [cast_irrel hc (congrArg (NDArray α) h)]
    subst h
    rfl
  have toN_heq {s s' : List ℕ} {a : Tensor α s} {b : Tensor α s'} (hs : s = s') (h : a ≍ b) :
    (toN a) ≍ (toN b) := by
    subst hs
    cases h
    rfl
  have resize_toT {s : List ℕ} (X : NDArray α s) (dim : Fin s.length) (n : ℕ) :
    toT (X.resize dim n) = (toT X).resize dim n := by
    rw [show X.resize dim n = toN ((toT X).resize dim n) from rfl, toT_toN]
  have reshape_toT {s s' : List ℕ} (X : NDArray α s) (h : s.prod ∣ s'.prod) :
    toT (X.reshape s' h) = (toT X).reshape s' h := by
    rw [show X.reshape s' h = toN ((toT X).reshape s' h) from rfl, toT_toN]
  have bmm_toT {b : List ℕ} {m k n : ℕ}
    (A : NDArray α (b ++ [m, k])) (B : NDArray α (b ++ [k, n])) :
    toT (A.bmm B) = (toT A).bmm (toT B) := by
    rw [show A.bmm B = toN ((toT A).bmm (toT B)) from rfl, toT_toN]
  have select_toT {s : List ℕ} (X : NDArray α s) (offset : Fin s.length) (i : Fin s[offset]) :
    toT (X.select offset i) = (toT X).select offset i := by
    rw [show X.select offset i = toN ((toT X).select offset i) from rfl, toT_toN]
  have hmain := main h_s (toT X) (toT Y)
  simp only [SEq] at hmain ⊢
  obtain ⟨hs, hheq⟩ := hmain
  refine ⟨hs, ?_⟩
  have hs0 : s.length ≠ 0 := by omega
  have hn0 : [n'].length ≠ 0 := by simp
  have h_einsum : X.einsum Y = toN ((toT X).einsum (toT Y)) := by
    unfold NDArray.einsum
    simp only [hs0, hn0]
    rfl
  rw [h_einsum]
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let nn := n ⊔ n'
  let dim : Fin (batch_size ++ [k, n]).length := ⟨batch_size.length + 1, by grind⟩
  have hlist : s = batch_size ++ [k, n] := by
    rwa [EqAppendTake__ListGet.of.GeLength_2]
  have hset : (batch_size ++ [k, n]).set dim nn = batch_size ++ [k, nn] := by
    simp [dim]
  let X0 : NDArray α (batch_size ++ [k, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let Xt0 : Tensor α (batch_size ++ [k, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) (toT X)
  let X1 : NDArray α (batch_size ++ [k, nn]) := cast (congrArg (NDArray α) hset) (X0.resize dim nn)
  let Xt1 : Tensor α (batch_size ++ [k, nn]) := cast (congrArg (Tensor α) hset) (Xt0.resize dim nn)
  let Y0 : NDArray α [nn] := Y.resize ⟨0, by grind⟩ nn
  let Yt0 : Tensor α [nn] := (toT Y).resize ⟨0, by grind⟩ nn
  let Y1 : NDArray α (batch_size ++ [nn, 1]) := Y0.reshape (batch_size ++ [nn, 1]) (by simp)
  let Yt1 : Tensor α (batch_size ++ [nn, 1]) := Yt0.reshape (batch_size ++ [nn, 1]) (by simp)
  let ndRhs := (X1.bmm Y1).select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩
  let tRhs := (Xt1.bmm Yt1).select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩
  have hX0 : toT X0 = Xt0 := by
    unfold X0 Xt0
    rw [cast_toT hlist]
  have hX1 : toT X1 = Xt1 := by
    unfold X1 Xt1
    rw [cast_toT hset, resize_toT, hX0]
  have hY0 : toT Y0 = Yt0 := by
    have : Y0 = toN Yt0 := by
      unfold Y0 Yt0
      rfl
    rw [this, toT_toN]
  have hY1 : toT Y1 = Yt1 := by
    have : Y1 = toN ((toT Y0).reshape (batch_size ++ [nn, 1]) (by simp)) := by
      unfold Y1
      rfl
    rw [this, toT_toN, hY0]
  have hpush : toT ndRhs = tRhs := by
    unfold ndRhs tRhs
    rw [select_toT, bmm_toT, hX1, hY1]
  conv_rhs =>
    rw [cast_irrel _ (congrArg (NDArray α) hset)]
    rw [cast_irrel _ (congrArg (NDArray α) hlist)]
  change toN ((toT X).einsum (toT Y)) ≍ ndRhs
  rw [show ndRhs = toN tRhs by rw [← hpush, toN_toT]]
  exact toN_heq hs hheq


-- created on 2026-08-14
-- updated on 2026-12-14
