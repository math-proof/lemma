import Lemma.Int.EqNegToNatNeg.of.Lt_0
import Lemma.Tensor.PermuteMap.eq.MapPermute.of.GtLength
import Lemma.Tensor.PermuteMap.eq.MapPermute__Neg.of.GtLength_Add
import Lemma.Tensor.SEqPermuteS__Neg.of.Le
open Tensor Bool Int List


@[path]
private lemma main
  {f : α → β}
-- given
  (X : Tensor α s)
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  (X.map f).permute i d ≃ (X.permute i d).map f := by
-- proof
  if h_d : d ≥ 0 then
    have h_toNat := EqToNat.of.Ge_0 h_d
    if h_zero : d = 0 then
      subst h_zero
      exact (SEqPermute (i := i) (s := s) (α := β) (X.map f)).trans (SEq.symm (MapCast.as.Map.of.Eq (Eq_Permute i) (X := X) (f := f)))
    else
      exact h_toNat ▸ PermuteMap.eq.MapPermute.of.GtLength
        (h_i := by grind) (i := i) (X := X) (d := d.toNat) (f := f)
  else
    have h_neg : d < 0 := by omega
    have h_toNat := EqNegToNatNeg.of.Lt_0 h_neg
    if h_bound : i ≥ (-d).toNat then
      let k := (-d).toNat
      have h_idx : i = ⟨↑i - k + k, by grind⟩ := Fin.ext (by grind)
      have h := PermuteMap.eq.MapPermute__Neg.of.GtLength_Add (i := i - k) (d := k) (h_i := by grind) (X := X) (f := f)
      rw [← h_idx] at h
      have h_off : (-↑k : ℤ) = d := by grind
      rwa [h_off] at h
    else
      have h_X := SEqPermuteS__Neg.of.Le (i := i) (d := (-d).toNat) (by grind) X
      have h_X_map := SEqPermuteS__Neg.of.Le (i := i) (d := (-d).toNat) (by grind) (X.map f)
      rw [h_toNat] at h_X h_X_map
      have h_X' : X.permute i d ≃ X.permute i (-i) := by simpa using h_X
      have h_reduced : (X.map f).permute i (-i) ≃ (X.permute i (-i)).map f := by
        have h0 := PermuteMap.eq.MapPermute__Neg.of.GtLength_Add (i := 0) (d := (i : ℕ))
          (h_i := by omega) (X := X) (f := f)
        have hi_eq : (⟨0 + (i : ℕ), by omega⟩ : Fin s.length) = i := by
          apply Fin.ext
          simp
        rwa [hi_eq] at h0
      refine h_X_map.trans (h_reduced.trans ?_)
      apply (MapCast.as.Map.of.Eq h_X'.symm.1 (X := X.permute i (-i)) (f := f)).symm.trans (SEq.of.Eq (congrArg (Tensor.map f) (SEq.cast h_X'.symm)))

@[path]
private lemma ndarray
  {f : α → β}
-- given
  (X : NDArray α s)
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  (X.map f).permute i d ≃ (X.permute i d).map f := by
-- proof
  if h_d : d ≥ 0 then
    have h_toNat := EqToNat.of.Ge_0 h_d
    if h_zero : d = 0 then
      subst h_zero
      exact (SEqPermute.ndarray (i := i) (s := s) (α := β) (X.map f)).trans (SEq.symm (MapCast.as.Map.of.Eq.ndarray (Eq_Permute i) (X := X) (f := f)))
    else
      exact h_toNat ▸ PermuteMap.eq.MapPermute.of.GtLength.ndarray
        (h_i := by grind) (i := i) (X := X) (d := d.toNat) (f := f)
  else
    have h_neg : d < 0 := by omega
    have h_toNat := EqNegToNatNeg.of.Lt_0 h_neg
    if h_bound : i ≥ (-d).toNat then
      let k := (-d).toNat
      have h_idx : i = ⟨↑i - k + k, by grind⟩ := Fin.ext (by grind)
      have h := PermuteMap.eq.MapPermute__Neg.of.GtLength_Add.ndarray (i := i - k) (d := k) (h_i := by grind) (X := X) (f := f)
      rw [← h_idx] at h
      have h_off : (-↑k : ℤ) = d := by grind
      rwa [h_off] at h
    else
      have h_X := SEqPermuteS__Neg.of.Le.ndarray (i := i) (d := (-d).toNat) (by grind) X
      have h_X_map := SEqPermuteS__Neg.of.Le.ndarray (i := i) (d := (-d).toNat) (by grind) (X.map f)
      rw [h_toNat] at h_X h_X_map
      have h_X' : X.permute i d ≃ X.permute i (-i) := by simpa using h_X
      have h_reduced : (X.map f).permute i (-i) ≃ (X.permute i (-i)).map f := by
        have h0 := PermuteMap.eq.MapPermute__Neg.of.GtLength_Add.ndarray (i := 0) (d := (i : ℕ))
          (h_i := by omega) (X := X) (f := f)
        have hi_eq : (⟨0 + (i : ℕ), by omega⟩ : Fin s.length) = i := by
          apply Fin.ext
          simp
        rwa [hi_eq] at h0
      refine h_X_map.trans (h_reduced.trans ?_)
      apply (MapCast.as.Map.of.Eq.ndarray h_X'.symm.1 (X := X.permute i (-i)) (f := f)).symm.trans (SEq.of.Eq (congrArg (NDArray.map f) (SEq.cast h_X'.symm)))


-- created on 2026-08-07
-- updated on 2026-12-23
