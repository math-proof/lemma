import Instance.Data.Tensor.Defs.Part3
import Instance.Data.Tensor.Tensor
open Tensor


@[path]
private lemma main
  [Monoid α]
-- given
  (a : α)
  (n : ℕ) :
-- imply
  (a : Tensor α []) ^ n = ⟨[a ^ n], by simp⟩ := by
-- proof
  let a0 : Tensor α [] := a
  apply Eq.of.EqDataS
  apply Subtype.ext
  show (a0 ^ n).data.val = [a ^ n]
  induction n with
  | zero =>
    simp [pow_zero]
    rfl
  | succ m ih =>
    rw [pow_succ]
    simp [HMul.hMul, Mul.mul]
    cases hL : (a0 ^ m).data with
    | mk xs hxs =>
      cases hR : a0.data with
      | mk ys hys =>
        simp
        have hxs' : xs = [a ^ m] := by
          have := ih
          rwa [hL] at this
        have hys' : ys = [a] := by
          have : a0.data.val = [a] := rfl
          rwa [hR] at this
        simp [hxs', hys']
        simp [List.Vector.map₂, List.zipWith]
        exact (pow_succ a m).symm

@[path]
private lemma ndarray
  [Monoid α]
-- given
  (a : α)
  (n : ℕ) :
-- imply
  (a : NDArray α []) ^ n = ⟨fun _ => a ^ n⟩ := by
-- proof
  rfl


-- created on 2026-09-07
-- updated on 2026-12-11
