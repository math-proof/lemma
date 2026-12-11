import Lemma.Fin.Eq_Fin.of.EqVal
import Lemma.Vector.GetIndices.eq.AddMul
import Lemma.Vector.EqGetRange
import Lemma.Nat.AddMul.lt.Mul
import Lemma.Nat.Ne_0
import Lemma.Rat.Div.le.Zero.of.Le_0
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.SEq.of.Eq_0.Eq_0
import Instance.HEqual.FunctionFin.FunctionFin
open Int Nat Rat Vector List Fin Set


@[path]
private lemma main
-- given
  (s : List.Vector α (m * n))
  (j : Fin n) :
-- imply
  s[j :: n] ≃ (List.Vector.range m).map fun i : Fin m => s[i * n + j]'(AddMul.lt.Mul i j) := by
-- proof
  if h_m : m = 0 then
    subst h_m
    simp
    apply SEq.of.Eq_0.Eq_0
    ·
      simp [Slice.length]
      rw [EqAdd_Mul_DivSub1Sign_2]
      rw [EqToNat]
      apply @Nat.LeCeil.of.Le
      simp
      apply Div.le.Zero.of.Le_0
      simp
    ·
      rfl
  else
    simp [show ¬n < 0 by omega]
    rw [MulCoeS.eq.CoeMul]
    have := Ne_0 j
    have h_j := j.isLt
    apply SEq.of.All_EqGetS.Eq
    ·
      intro t
      have h_t := t.isLt
      simp [EqLengthSlice_Mul.of.Lt h_j] at h_t
      simp only [GetElem.getElem]
      simp [EqGetRange.fin]
      unfold List.Vector.getSlice
      simp [GetElem.getElem]
      apply congrArg
      simp [List.Vector.length]
      apply Eq_Fin.of.EqVal
      apply GetIndices.eq.AddMul ⟨t, h_t⟩
    ·
      simp [EqLengthSlice_Mul.of.Lt h_j]

@[path]
private lemma Fun
-- given
  (s : Fin (m * n) → α)
  (j : Fin n) :
-- imply
  s[j : m * n : n] ＝
    ((Function.range m).map fun i : Fin m => s[i * n + j]'(AddMul.lt.Mul i j)) := by
-- proof
  if h_m : m = 0 then
    subst h_m
    simp
    apply SEq.of.Eq_0.Eq_0.fun
    ·
      simp [Slice.length]
      rw [EqAdd_Mul_DivSub1Sign_2]
      rw [EqToNat]
      apply @Nat.LeCeil.of.Le
      simp
      apply Div.le.Zero.of.Le_0
      simp
    ·
      rfl
  else
    simp
    rw [MulCoeS.eq.CoeMul]
    have := Ne_0 j
    have h_j := j.isLt
    apply SEq.of.All_EqGetS.Eq.fun
    ·
      intro t
      have h_t := t.isLt
      simp [EqLengthSlice_Mul.of.Lt h_j] at h_t
      simp only [GetElem.getElem]
      simp
      unfold Function.getSliceFin
      apply congrArg
      simp [Slice.indices]
      apply Eq_Fin.of.EqVal
      apply GetIndices.eq.AddMul.fun ⟨t, h_t⟩ j
    ·
      simp [EqLengthSlice_Mul.of.Lt h_j]


-- created on 2025-11-07
-- updated on 2026-12-07
