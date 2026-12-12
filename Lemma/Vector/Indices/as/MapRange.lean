import Lemma.List.EqLengthSlice_CoeMul.of.Lt
import Lemma.Nat.AddMul.lt.Mul
import Lemma.Fin.Eq_Fin.of.EqVal
import Lemma.Vector.EqGetRange.of.Lt
import Lemma.Vector.GetIndices.eq.AddMul
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open Vector List Nat Fin Set


/--
attribute generated:
- [path](?lemma=Vector.Indices.as.MapRange)
- [cast](?lemma=Vector.Indices.eq.Cast_MapRange)
-/
@[path, cast]
private lemma main
  {n : ℕ}
-- given
  (j : Fin n)
  (m : ℕ):
-- imply
  List.Vector.indices ⟨j, m * n, n⟩ (m * n) ≃ (List.Vector.range m).map fun i : Fin m => ⟨↑i * n + j, AddMul.lt.Mul i j⟩ := by
-- proof
  apply SEq.of.All_EqGetS.Eq
  ·
    intro t
    have h_t := t.isLt
    simp [EqLengthSlice_Mul.of.Lt] at h_t
    simp [EqGetRange.of.Lt]
    apply Eq_Fin.of.EqVal
    simp only [GetElem.getElem]
    rw [GetIndices.eq.AddMul ⟨t, h_t⟩ j]
  ·
    apply EqLengthSlice_CoeMul.of.Lt
    simp

@[path, cast]
private lemma Fun
  {n : ℕ}
-- given
  (j : Fin n)
  (m : ℕ) :
-- imply
  SEq (Vector := fun k => Fin k → Fin (m * n)) (Slice.indices ⟨j, m * n, n⟩ (m * n)) ((Function.range m).map fun i : Fin m => ⟨↑i * n + j, AddMul.lt.Mul i j⟩) := by
-- proof
  have h_len : (⟨j, m * n, n⟩ : Slice).length (m * n) = m :=
    EqLengthSlice_CoeMul.of.Lt j.isLt m
  apply SEq.of.All_EqGetS.Eq.fun h_len
  intro t
  apply Eq_Fin.of.EqVal
  simpa [Function.range, Function.map, GetElem.getElem] using
    GetIndices.eq.AddMul.fun (Fin.cast h_len t) j

@[path, cast]
private lemma Comm
  {n : ℕ}
-- given
  (j : Fin n)
  (m : ℕ):
-- imply
  List.Vector.indices ⟨j, n * m, n⟩ (n * m) ≃ (List.Vector.range m).map fun i : Fin m => ⟨↑i * n + j, AddMul.lt.Mul.comm i j⟩ := by
-- proof
  apply SEq.of.All_EqGetS.Eq
  ·
    intro t
    have h_t := t.isLt
    simp [EqLengthSlice_Mul.of.Lt.comm] at h_t
    simp [EqGetRange.of.Lt]
    apply Eq_Fin.of.EqVal
    simp only [GetElem.getElem]
    rw [GetIndices.eq.AddMul.comm ⟨t, h_t⟩ j]
  ·
    apply EqLengthSlice_CoeMul.of.Lt.comm
    simp

@[path, cast]
private lemma Fun_Comm
  {n : ℕ}
-- given
  (j : Fin n)
  (m : ℕ) :
-- imply
  SEq (Vector := fun k => Fin k → Fin (n * m)) (Slice.indices ⟨j, n * m, n⟩ (n * m)) ((Function.range m).map fun i : Fin m => ⟨↑i * n + j, AddMul.lt.Mul.comm i j⟩) := by
-- proof
  have h_len : (⟨j, n * m, n⟩ : Slice).length (n * m) = m :=
    EqLengthSlice_CoeMul.of.Lt.comm j.isLt m
  apply SEq.of.All_EqGetS.Eq.fun h_len
  intro t
  apply Eq_Fin.of.EqVal
  simpa [Function.range, Function.map, GetElem.getElem] using
    GetIndices.eq.AddMul.fun_Comm (Fin.cast h_len t) j


-- created on 2025-11-10
-- updated on 2026-12-12
