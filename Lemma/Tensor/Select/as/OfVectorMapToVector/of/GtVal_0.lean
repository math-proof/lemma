import Lemma.Tensor.Select.eq.OfVectorMapToVector.of.GtLength
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Select.as.OfVectorMapToVector.of.GtVal_0)
- [cast](?lemma=Tensor.Select.eq.Cast_OfVectorMapToVector.of.GtVal_0)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (X : Tensor α s)
  (i : Fin s[d]) :
-- imply
  X.select d i ≃ Tensor.OfVector (X.toVector.map (·.select ⟨d - 1, by grind⟩ ⟨i, by grind⟩)) := by
-- proof
  match s with
  | [] =>
    nomatch d
  | n :: s =>
    match d with
    | ⟨0, _⟩ =>
      nomatch h_d
    | ⟨j + 1, h⟩ =>
      have h_j : s.length > j := Nat.lt_succ_iff.mp h
      have hi : i < s[j] := i.isLt
      apply SEq.of.SEqDataS.Eq
      ·
        simp
      ·
        rw [Select.eq.OfVectorMapToVector.of.GtLength (X := X) (d := j) (i := ⟨i, hi⟩) (h := h_j)]
        rfl

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {d : Fin s.length}
-- given
  (h_d : d.val > 0)
  (X : NDArray α s)
  (i : Fin s[d]) :
-- imply
  X.select d i ≃ NDArray.OfVector (fun k => (X.toVector k).select ⟨d - 1, by grind⟩ ⟨i, by grind⟩) := by
-- proof
  match s with
  | [] =>
    nomatch d
  | n :: s =>
    match d with
    | ⟨0, _⟩ =>
      nomatch h_d
    | ⟨j + 1, h⟩ =>
      have h_j : s.length > j := Nat.lt_succ_iff.mp h
      have hi : i < s[j] := i.isLt
      apply SEq.of.SEqDataS.Eq.ndarray
      ·
        simp
      ·
        rw [Select.eq.OfVectorMapToVector.of.GtLength.ndarray (X := X) (d := j) (i := ⟨i, hi⟩) (h := h_j)]
        rfl


-- created on 2026-07-23
-- updated on 2026-12-20
