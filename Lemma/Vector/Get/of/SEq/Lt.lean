import Lemma.Vector.Length.of.SEq
import Lemma.Vector.All_EqGetS.of.SEq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


/--
attribute generated:
- [path](?lemma=Vector.Get.of.SEq.Lt)
- [fin](?lemma=Vector.Get.of.SEq.Lt.fin)
-/
@[path, fin]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
  {i : ℕ}
-- given
  (h_i : i < n)
  (h : a ≃ b) :
-- imply
  have h_length := Length.of.SEq h
  have h_length : n = m := by
    simp [List.Vector.length] at h_length
    assumption
  have : i < m := by rwa [← h_length]
  a[i] = b[i] := by
-- proof
  intro h_length h_length h_i_m
  simp [GetElem.getElem]
  have hi : i < a.val.length := by
    simpa using h_i
  have hi : i < b.val.length := by
    simpa using h_i_m
  have h : a.val[i] = b.val[i] := by
    have h := All_EqGetS.of.SEq h
    specialize h ⟨i, by simp_all⟩
    aesop
  simp [List.Vector.get]
  simp_all

@[path, Fun]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
  {i : Fin n}
-- given
  (h : a ＝ b) :
-- imply
  a[i] = b[Fin.cast h.left i] := by
-- proof
  let ⟨h_n, h⟩ := h
  subst h_n
  simp [HEq.eq h]


-- created on 2025-11-02
-- updated on 2026-12-04
