import Lemma.Tensor.Pad1ZipWithLcmPad1.eq.ZipWithLcmPad1.of.Le.LeMaxLength
import Lemma.Tensor.WrapFlatPad1Pad1.eq.WrapFlatPad1.of.EqLength.Le.Le_Length
import Lemma.Tensor.WrapFlatWrapFlat.eq.WrapFlat.of.NeProd_0.Forall₂Dvd.Forall₂Dvd
import Lemma.List.Forall₂DvdRight_ZipWithLcm.of.EqLengthS
open List Tensor


/--
Wrapping `B` through `A.mul B`, then through `(A.mul B).mul C`,
is wrapping `B` directly into the ternary output.
-/
@[path]
private lemma main
  {s s' s'' : List ℕ}
-- given
  (i : ℕ)
  (h₀ : (List.mul_shape s s').prod ≠ 0)
  (h₁ : (List.mul_shape (List.mul_shape s s') s'').prod ≠ 0) :
-- imply
  List.wrapFlat (pad1 s' (s.length ⊔ s'.length)) (List.mul_shape s s')
    (List.wrapFlat
      (pad1 (List.mul_shape s s')
        ((List.mul_shape s s').length ⊔ s''.length))
      (List.mul_shape (List.mul_shape s s') s'') i) =
    List.wrapFlat (pad1 s' (s.length ⊔ s'.length ⊔ s''.length))
      (List.mul_shape (List.mul_shape s s') s'') i := by
-- proof
  have := h₁
  clear this
  let r := s.length ⊔ s'.length ⊔ s''.length
  let n := s.length ⊔ s'.length
  have hn : n ≤ r := le_sup_left
  have hABlen : (List.mul_shape s s').length = n := mul_shape_length s s'
  have hpadn : (List.mul_shape s s').length ⊔ s''.length = r := by
    rw [hABlen]
  have hmid :
    pad1 (List.mul_shape s s') r =
      (pad1 s r).zipWith Nat.lcm (pad1 s' r) := by
    rw [mul_shape_eq]
    exact Pad1ZipWithLcmPad1.eq.ZipWithLcmPad1.of.Le.LeMaxLength (n := n) (m := r) le_rfl hn
  have hsm :
    List.Forall₂ (fun a b => a ∣ b) (pad1 s' r)
      ((pad1 s r).zipWith Nat.lcm (pad1 s' r)) :=
    Forall₂DvdRight_ZipWithLcm.of.EqLengthS _ _ (by rw [pad1_length s r (by simp [r]), pad1_length s' r (by simp [r])])
  have hmo :
    List.Forall₂ (fun a b => a ∣ b)
      ((pad1 s r).zipWith Nat.lcm (pad1 s' r))
      (List.mul_shape (List.mul_shape s s') s'') := by
    have : List.mul_shape (List.mul_shape s s') s'' =
        (pad1 (List.mul_shape s s') r).zipWith Nat.lcm (pad1 s'' r) := by
      rw [mul_shape_eq, hpadn]
    rw [this, hmid]
    exact Forall₂DvdLeft_ZipWithLcm.of.EqLengthS _ _ (by rw [LengthZipWithLcm.eq.Length.of.EqLengthS _ _ (by rw [pad1_length s r (by simp [r]), pad1_length s' r (by simp [r])]), pad1_length s r (by simp [r]), pad1_length s'' r (by simp [r])])
  have hmid_ne : ((pad1 s r).zipWith Nat.lcm (pad1 s' r)).prod ≠ 0 := by
    simpa only [← hmid, pad1_prod] using h₀
  have hcomp :=
    WrapFlatWrapFlat.eq.WrapFlat.of.NeProd_0.Forall₂Dvd.Forall₂Dvd (s := pad1 s' r) (u := (pad1 s r).zipWith Nat.lcm (pad1 s' r))
      (o := List.mul_shape (List.mul_shape s s') s'') i hsm hmo hmid_ne
  have hpad :=
    WrapFlatPad1Pad1.eq.WrapFlatPad1.of.EqLength.Le.Le_Length (s := s') (o := List.mul_shape s s') le_sup_right hn hABlen
      (List.wrapFlat (pad1 (List.mul_shape s s')
        ((List.mul_shape s s').length ⊔ s''.length))
        (List.mul_shape (List.mul_shape s s') s'') i)
  rw [hpadn] at hpad ⊢
  rwa [← hpad, hmid]


-- created on 2026-10-07
-- updated on 2026-12-29
