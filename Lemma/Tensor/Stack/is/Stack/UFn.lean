import Lemma.Tensor.Stack.eq.AppendStackS
import Lemma.Tensor.Eq.is.GetSlice.Get
import Lemma.Tensor.GetSliceStack.as.Stack_UFn
open Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.Stack.is.Stack.UFn)
- [comm](?lemma=Tensor.Stack.UFn.is.Stack)
- [mp](?lemma=Tensor.Stack.UFn.of.Stack)
- [mpr](?lemma=Tensor.Stack.of.Stack.UFn)
-/
@[path, comm, mp, mpr]
private lemma main
-- given
  (n : ℕ)
  (f g : ℕ → Tensor α s) :
-- imply
  [i < n + 1] f i = [i < n + 1] g i ↔ [i < n] f i = [i < n] g i ∧ f n = g n := by
-- proof
  constructor
  ·
    intro h
    let ⟨h_slice, h_n⟩ := Tensor.GetSlice.Get.of.Eq h
    constructor
    ·
      apply Eq.of.SEq
      have h_f := GetSliceStack.as.Stack_UFn f n 1
      rw [h_slice] at h_f
      apply h_f.symm.trans
      apply GetSliceStack.as.Stack_UFn g n 1
    ·
      simp only [GetElem.getElem] at h_n
      repeat erw [EqGetStack.fun.fin] at h_n
      assumption
  ·
    intro ⟨h₀, h₁⟩
    calc
      _ = Tensor.vstack ([i < n] f i) ([i < 1] f (n + i)) := Stack.eq.AppendStackS f
      _ = Tensor.vstack ([i < n] g i) ([i < 1] g (n + i)) := by
        rw [h₀]
        congr 1
        apply Eq.of.All_EqGetS
        intro i
        fin_cases i
        repeat rw [EqGetStack]
        simpa
      _ = [i < n + 1] g i := (Stack.eq.AppendStackS g).symm


-- created on 2019-05-01
-- updated on 2026-12-06
