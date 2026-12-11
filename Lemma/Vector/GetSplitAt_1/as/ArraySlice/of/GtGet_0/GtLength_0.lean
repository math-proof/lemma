import Lemma.List.ProdTake_1.eq.Get_0.of.GtLength_0
import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Nat.EqMin.of.Le
import Lemma.Vector.SEqArraySliceS.of.SEq.Eq.Eq
import Lemma.Bool.SEqCast.of.Eq
import Lemma.Vector.EqGetRange.of.Lt
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open List Vector Bool Nat


/--
attribute generated:
- [path](?lemma=Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0)
- [comm](?lemma=Vector.ArraySlice.as.GetSplitAt_1.of.GtGet_0.GtLength_0)
-/
@[path, comm]
private lemma main
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : List.Vector α s.prod) :
-- imply
  have : i < (s.take 1).prod := by simpa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s] using h_i
  (v.splitAt 1)[i] ≃ v.array_slice (i * s.tail.prod) s.tail.prod := by
-- proof
  intro
  unfold List.Vector.splitAt
  simp
  unfold List.Vector.unflatten
  simp
  apply SEqCast.of.SEq.Eq
  ·
    rw [EqMin.of.Le]
    apply Le_SubMulS.of.Lt
    simp
  ·
    apply SEqArraySliceS.of.SEq.Eq.Eq
    ·
      simp [EqGetRange.of.Lt]
    ·
      simp
    ·
      apply SEqCast.of.Eq
      apply Prod.eq.MulProdS

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : Fin s.prod → α) :
-- imply
  have : i < (s.take 1).prod := by simpa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s] using h_i
  (v.splitAt 1)[i] ＝ v.array_slice (i * s.tail.prod) s.tail.prod := by
-- proof
  intro h_i'
  cases s with
  | nil => contradiction
  | cons a t =>
    have h_i_a : i < a := by simpa using h_i
    have h_len : t.prod ≤ a * t.prod - i * t.prod :=
      Le_SubMulS.of.Lt h_i_a t.prod
    have h_min : min t.prod (a * t.prod - i * t.prod) = t.prod := by
      rw [EqMin.of.Le h_len]
    let row : Fin ((a :: t).drop 1).prod → α :=
      (v.splitAt 1)[i]'(by simpa using h_i')
    let sl : Fin (min ((a :: t).tail.prod) ((a :: t).prod - i * (a :: t).tail.prod)) → α :=
      v.array_slice (i * (a :: t).tail.prod) (a :: t).tail.prod
    have h_idx : ((a :: t).drop 1).prod =
        min ((a :: t).tail.prod) ((a :: t).prod - i * (a :: t).tail.prod) := by
      simp [h_min]
    apply SEq.of.All_EqGetS.Eq.fun h_idx
    intro j
    change row[j] = sl[j.cast h_idx]
    dsimp only [row, sl]
    rw [GetElem.fin_apply]
    unfold Function.splitAt Function.array_slice
    dsimp only
    apply congrArg v
    apply Fin.ext
    simp only [List.tail_cons, List.drop_succ_cons, List.drop_zero]
    change j.val + t.prod * i = i * t.prod + (j.cast h_idx).val
    rw [Fin.val_cast, Nat.mul_comm t.prod i, Nat.add_comm]


-- created on 2025-07-08
-- updated on 2026-12-03
