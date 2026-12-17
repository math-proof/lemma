import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.EqMap0_0.of.EqUFn_0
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
  (0 : Tensor α s).permuteTail d = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp only [Tensor.permuteTail, EqData0'0, EqSplitAt0_0]
  rw [EqMap0_0.of.EqUFn_0 (fun data => ((⟨data⟩ : Tensor α _).rotate _).data)
        (by simp [EqTensor0'0, Rotate0.eq.Zero, EqData0'0])]
  simp [Flatten0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by simp [List.prod_append])]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (d : ℕ) :
-- imply
  (0 : NDArray α s).permuteTail d = 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  change (cast (congrArg (fun n => Fin n → α) (by simp [List.prod_append]))
    (Function.flatten fun a =>
      (NDArray.rotate (X := ⟨Function.splitAt (0 : Fin s.prod → α)
        (s.length - d) a⟩) (_ ⊓ s.length - 1)).data)) i = 0
  have hzero (a : Fin (s.take (s.length - d)).prod) :
    (⟨Function.splitAt (0 : Fin s.prod → α) (s.length - d) a⟩ :
      NDArray α (s.drop (s.length - d))) = 0 := rfl
  simp only [hzero, Rotate0.eq.Zero.ndarray]
  have hflat : Function.flatten (fun a : Fin (s.take (s.length - d)).prod =>
      NDArray.data (0 : NDArray α ((s.drop (s.length - d)).rotate
        (d ⊓ s.length - 1)))) = 0 := by
    funext j
    rfl
  rw [hflat]
  have hcast {m : ℕ} (h : m = (s.take (s.length - d) ++ (s.drop (s.length - d)).rotate (d ⊓ s.length - 1)).prod) :
    cast (congrArg (fun n => Fin n → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  exact congrFun (hcast (by simp [List.prod_append])) i


-- created on 2026-09-16
-- updated on 2026-12-15
