import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Tensor.EqTensor0'0
import Lemma.Tensor.Rotate0.eq.Zero
open Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (d : ℕ) :
-- imply
  (0 : Tensor α s).permuteHead d = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.permuteHead, EqData0'0, EqSplitAt0_0,
    EqTensor0'0, Rotate0.eq.Zero, Flatten0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by simp [List.prod_append])]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (d : ℕ) :
-- imply
  (0 : NDArray α s).permuteHead d = 0 := by
-- proof
  have hcastND {s s' : List ℕ} (h : s = s') :
    cast (congrArg (NDArray α) h) (0 : NDArray α s) = 0 := by
    subst h
    rfl
  cases d with
  | zero =>
    simp only [NDArray.permuteHead]
    apply congrArg NDArray.mk
    funext i
    have hcast {m : ℕ} (h : m = s.prod) :
      cast (congrArg (fun n => Fin n → α) h) (0 : Fin m → α) = 0 := by
      cases h
      rfl
    exact congrFun (hcast rfl) i
  | succ d =>
    cases d with
    | zero =>
      have hshape : s = (s.take 1).rotate 1 ++ s.drop 1 := by
        cases s <;> simp
      simp only [NDArray.permuteHead]
      exact hcastND hshape
    | succ d =>
  change (0 : NDArray α s).permuteHead (d + 2) = 0
  apply congrArg NDArray.mk
  funext i
  change (cast (congrArg (fun n => Fin n → α) (by simp [List.prod_append]))
    (Function.flatten (NDArray.rotate
      (X := ⟨Function.splitAt (0 : Fin s.prod → α) (d + 2)⟩) 1).data)) i = 0
  have hzero : (⟨Function.splitAt (0 : Fin s.prod → α) (d + 2)⟩ :
      NDArray (Fin (s.drop (d + 2)).prod → α) (s.take (d + 2))) = 0 := rfl
  rw [hzero, Tensor.Rotate0.eq.Zero.ndarray]
  have hflat : Function.flatten (NDArray.data (0 :
      NDArray (Fin (s.drop (d + 2)).prod → α) ((s.take (d + 2)).rotate 1))) = 0 := by
    funext j
    rfl
  rw [hflat]
  have hcast {m : ℕ} (h : m = ((s.take (d + 2)).rotate 1 ++ s.drop (d + 2)).prod) :
    cast (congrArg (fun n => Fin n → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  exact congrFun (hcast (by simp [List.prod_append])) i


-- created on 2026-09-16
-- updated on 2026-12-17
