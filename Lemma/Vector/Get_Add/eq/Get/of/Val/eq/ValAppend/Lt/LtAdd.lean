import Mathlib.Data.Fin.Tuple.Basic
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Nat.Eq.Eq.UFn
import Lemma.Vector.ValAppend.eq.AppendValS
import Lemma.List.LengthAppend.eq.AddLengthS
import Lemma.List.Get.of.Eq.GtLength
open List Vector Bool Nat


@[path]
private lemma main
  {a : List.Vector α N}
  {b : List.Vector α m}
  {c : List.Vector α n}
-- given
  (h₀ : m + i < N)
  (h₁ : i < n)
  (h₂ : a.val = (b ++ c).val) :
-- imply
  a[m + i] = c[i] := by
-- proof
  rw [ValAppend.eq.AppendValS] at h₂
  simp only [GetElem.getElem]
  have h₀ := h₀
  have h₁ := h₁
  simp_all [List.Vector.get]

@[path]
private lemma Fun
  {a : Fin N → α}
  {b : Fin m → α}
  {c : Fin n → α}
-- given
  (h₀ : m + i < N)
  (h₁ : i < n)
  (h₂ : List.ofFn a = List.ofFn (b ++ c)) :
-- imply
  a[m + i] = c[i] := by
-- proof
  rw [GetElem.fin_apply a (m + i) h₀, GetElem.fin_apply c i h₁]
  have h₂' : List.ofFn a = List.ofFn b ++ List.ofFn c := by
    rw [show b ++ c = Fin.append b c from rfl] at h₂
    simpa [List.ofFn_fin_append] using h₂
  have hlen : m + i < (List.ofFn b ++ List.ofFn c).length := by
    rw [← h₂']
    simpa [List.length_ofFn] using h₀
  calc
    _ = (List.ofFn a)[m + i]'(by simpa [List.length_ofFn] using h₀) := by
      simp [List.getElem_ofFn]
    _ = (List.ofFn b ++ List.ofFn c)[m + i]'hlen := by
      simp [h₂']
    _ = (List.ofFn c)[i]'(by simpa [List.length_ofFn] using h₁) := by
      simp [List.getElem_append_right, List.length_ofFn]
    _ = c ⟨i, h₁⟩ := by
      simp [List.getElem_ofFn]


-- created on 2025-05-31
-- updated on 2026-12-15
