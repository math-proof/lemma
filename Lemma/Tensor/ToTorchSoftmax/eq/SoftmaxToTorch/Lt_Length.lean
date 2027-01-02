import Def.Tensor.Tensor.Nat
import Lemma.Tensor.EqSelectKeepdim
import Lemma.Tensor.GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength
open Tensor Bool


private lemma entry
  {n : ℕ} {s : List ℕ}
-- given
  (X : NDArray α (n :: s))
  (i : Fin n)
  (j : s.Size) :
-- imply
  X.toTorch.data (i, j) = (X.get i).toTorch.data j := by
-- proof
  apply congrArg X.data
  apply Fin.ext
  change (s.equivFin j).val + s.prod * i.val = i.val * s.prod + (s.equivFin j).val
  ring

@[path]
private lemma main
  [Exp α]
  {s : List ℕ} {d : ℕ}
  {X : NDArray α s}
-- given
  (h : d < s.length) :
-- imply
  ((X.softmax d).toTorch : Torch.Tensor α s) = X.toTorch.softmax d := by
-- proof
  induction s generalizing d with
  | nil => simp at h
  | cons n s ih =>
    apply congrArg Torch.Tensor.mk
    funext ⟨i, j⟩
    change (X.softmax d).toTorch.data (i, j) = (X.toTorch.softmax d).data (i, j)
    rw [entry]
    cases d with
    | zero =>
      let Y := (Exp.exp X : NDArray α (n :: s))
      have hk : ((Y.sum 0).keepdim (s := n :: s) (d := 0)).get i = Y.sum 0 := by
        have he := Select_0.as.Get.of.GtLength_0.ndarray (s := n :: s) (by simp) ((Y.sum 0).keepdim (d := 0)) i
        erw [EqSelectKeepdim.ndarray (s := n :: s) (d := ⟨0, by simp⟩) (Y.sum 0) i] at he
        exact (Eq.of.SEq he).symm
      change Exp.exp ((X.get i).toTorch.data j) / (((Y.sum 0).keepdim (s := n :: s) (d := 0)).get i).toTorch.data j =
        Exp.exp (X.toTorch.data (i, j)) / (fun k : Fin n => Exp.exp (X.toTorch.data (k, j))).sum
      rw [hk, entry, Sum_0.eq.Sum_Get.ndarray]
      change _ / (∑ k : Fin n, Y.get k).data (s.equivFin j) = _
      erw [DataSum.eq.Sum_Data.ndarray (s := s) Finset.univ (fun k : Fin n => Y.get k)]
      simp only [Function.sum, finsum_eq_sum_of_fintype, Finset.sum_apply, entry]
      rfl
    | succ d =>
      have he : (X.softmax (d + 1)).get i = (X.get i).softmax d :=
        GetSoftmax.eq.SoftmaxGet.of.GtGet_0.Gt_0.GtLength.ndarray (d := d + 1) (i := i.val) h i.isLt X
      erw [he, ih (d := d) (X := X.get i) (by simpa using h)]
      have hg : (X.get i).toTorch = (⟨fun k => X.toTorch.data (i, k)⟩ : Torch.Tensor α s) := by
        apply congrArg Torch.Tensor.mk
        funext k
        exact (entry X i k).symm
      erw [hg]
      rfl


-- created on 2027-01-01
-- updated on 2027-01-02
