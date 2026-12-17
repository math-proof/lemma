import Mathlib.Data.Fin.Tuple.Basic
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.ValAppend.eq.AppendValS
import Lemma.List.GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength
open List Vector


/--
attribute generated:
- [path](?lemma=Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge)
- [fin](?lemma=Vector.GetAppend.eq.Get_Sub.of.Lt_Add.Ge)
-/
@[path, fin]
private lemma main
-- given
  (h₀ : i ≥ m)
  (h₁ : i < m + n)
  (a : List.Vector α m)
  (b : List.Vector α n) :
-- imply
  (a ++ b)[i] = b[i - m] := by
-- proof
  simp [GetElem.getElem]
  simp [List.Vector.get]
  simp [ValAppend.eq.AppendValS]
  rw [GetAppend.eq.Get_Sub_Length.of.GtLengthAppend.GeLength (by simpa using h₀) (by simpa using h₁)]
  simp_all

@[path, Fun]
private lemma Fun
  {i : Fin (m + n)}
-- given
  (h₀ : m ≤ i.val)
  (a : Fin m → α)
  (b : Fin n → α) :
-- imply
  (a ++ b)[i] = b[i - m] := by
-- proof
  conv_lhs =>
    rw [show i = Fin.natAdd m ⟨i.val - m, by omega⟩ from Fin.ext (Nat.add_sub_cancel' h₀).symm]
  exact Fin.append_right a b ⟨i.val - m, by omega⟩


-- created on 2025-05-31
-- updated on 2026-11-29
