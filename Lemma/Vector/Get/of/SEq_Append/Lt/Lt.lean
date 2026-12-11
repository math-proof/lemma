import Lemma.Vector.Get.of.Val.Lt.Lt
import Lemma.Vector.Val.of.SEq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {a : List.Vector α N}
  {b : List.Vector α m}
  {c : List.Vector α n}
-- given
  (h₀ : i < N)
  (h₁ : i < m)
  (h₂ : a ≃ b ++ c) :
-- imply
  a[i] = b[i] := by
-- proof
  apply Get.of.Val.Lt.Lt h₀ h₁
  apply Val.of.SEq h₂

@[path]
private lemma Fun
  {a : Fin N → α}
  {b : Fin m → α}
  {c : Fin n → α}
  {i : Fin N}
-- given
  (h₀ : i.val < m)
  (h₁ : a ＝ (b ++ c)) :
-- imply
  a[i] = b[i] := by
-- proof
  have hN : N = m + n := h₁.left
  have hEq : HEq a (b ++ c) := h₁.right
  subst hN
  have hab : a = b ++ c := eq_of_heq hEq
  rw [hab, GetElem.fin]
  show (b ++ c) i = b ⟨i.val, h₀⟩
  exact Fin.append_left b c ⟨i.val, h₀⟩


-- created on 2025-06-04
-- updated on 2026-12-02
