import Def.Data.Vector.Basic
import Instance.Data.Fin.Append
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Bool.UFn.of.Eq
import Lemma.Vector.ValAppend.eq.AppendValS
import Lemma.List.LengthAppend.eq.AddLengthS
import Lemma.List.Get.of.Eq.GtLength
import Lemma.List.GetAppend.eq.Get.of.GtLength
open List Vector Bool


@[path]
private lemma main
  {a : List.Vector α N}
  {b : List.Vector α m}
  {c : List.Vector α n}
-- given
  (h₀ : i < N)
  (h₁ : i < m)
  (h₂ : a.val = (b ++ c).val) :
-- imply
  a[i] = b[i] := by
-- proof
  rw [ValAppend.eq.AppendValS] at h₂
  simp only [GetElem.getElem]
  simp_all [List.Vector.get]

@[path]
private lemma Fun
  {a : Fin N → α}
  {b : Fin m → α}
  {c : Fin n → α}
  {i : Fin N}
-- given
  (h₀ : i.val < m)
  (h₁ : a.val = (b ++ c).val) :
-- imply
  a[i] = b[i] := by
-- proof
  simp only [Function.val] at h₁
  have hN : N = m + n := by
    have := congrArg List.length h₁
    simpa using this
  subst hN
  have hab : a = b ++ c := List.ofFn_inj.mp h₁
  rw [hab, GetElem.fin]
  show (b ++ c) i = b ⟨i.val, h₀⟩
  exact Fin.append_left b c ⟨i.val, h₀⟩


-- created on 2025-05-31
-- updated on 2026-11-29
