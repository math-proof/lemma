import Lemma.Vector.GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0
import Lemma.Nat.Mul.of.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector List Bool Nat


/--
attribute generated:
- [path](?lemma=Vector.ArraySlice.as.GetCast_SplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail.Eq_Prod)
- [comm](?lemma=Vector.GetCast_SplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.Eq_ProdTail.Eq_Prod)
- [cast](?lemma=Vector.ArraySlice.eq.Cast_GetCast_SplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail.Eq_Prod)
-/
@[path, comm, cast]
private lemma main
  {s : List ℕ}
-- given
  (h_m : m = s.prod)
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : List.Vector α m) :
-- imply
  let h := congrArg (List.Vector α) h_m
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  v.array_slice (i * n) n ≃ ((cast h v).splitAt 1)[i] := by
-- proof
  intro h h_i'
  have := GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0 h_s h_i (cast h v)
  apply SEq.of.SEq.SEq _ this
  apply SEqArraySliceS.of.SEq.Eq.Eq
  ·
    apply Mul.of.Eq.left h_n
  ·
    assumption
  ·
    aesop

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (h_m : m = s.prod)
  (h_n : n = s.tail.prod)
  (h_s : s.length > 0)
  (h_i : i < s[0])
  (v : Fin m → α) :
-- imply
  let h := congrArg (fun k => Fin k → α) h_m
  have : i < (s.take 1).prod := by rwa [ProdTake_1.eq.Get_0.of.GtLength_0 h_s]
  v.array_slice (i * n) n ＝ ((cast h v).splitAt 1)[i] := by
-- proof
  intro h h_i'
  apply SEq.of.SEq.SEq (Vector := fun k => Fin k → α) _
    ((GetSplitAt_1.as.ArraySlice.of.GtGet_0.GtLength_0.fun)
      h_s
      h_i
      (cast h v))
  apply SEqArraySliceS.of.SEq.Eq.Eq.fun
  ·
    apply Mul.of.Eq.left h_n
  ·
    assumption
  ·
    aesop


-- created on 2025-07-11
-- updated on 2026-12-05
