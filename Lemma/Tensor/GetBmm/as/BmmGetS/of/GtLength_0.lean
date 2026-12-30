import Lemma.Tensor.GetBmm.as.BmmGetS.of.Eq
open List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetBmm.as.BmmGetS.of.GtLength_0)
- [fin](?lemma=Tensor.GetBmm.as.BmmGetS.of.GtLength_0.fin)
- [cast](?lemma=Tensor.GetBmm.eq.Cast_BmmGetS.of.GtLength_0)
- [cast.fin](?lemma=Tensor.GetBmm.eq.Cast_BmmGetS.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h : bz.length > 0)
  (X : Tensor α (bz ++ [m, k]))
  (Y : Tensor α (bz ++ [k, n]))
  (i : Fin bz[0]) :
-- imply
  have h_bz : bz = bz[0] :: bz.tail := (EqConsGet_0Tail.GtLength_0 h).symm
  have h_X : bz ++ [m, k] = bz[0] :: bz.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) h_bz
  have h_Y : bz ++ [k, n] = bz[0] :: bz.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) h_bz
  let X' := cast (congrArg (Tensor α) h_X) X
  let Y' := cast (congrArg (Tensor α) h_Y) Y
  have h_i : i < (X.bmm Y).length := by
    rw [LengthBmm.eq.Length]
    rw [Length.eq.Get_0.of.GtLength_0 (by simp)]
    grind
  (X.bmm Y)[i]'h_i ≃ X'[i].bmm Y'[i] := by
-- proof
  intros h_bz h_X h_Y X' Y' h_i
  exact GetBmm.as.BmmGetS.of.Eq h_bz X Y i

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h : bz.length > 0)
  (X : NDArray α (bz ++ [m, k]))
  (Y : NDArray α (bz ++ [k, n]))
  (i : Fin bz[0]) :
-- imply
  have h_bz : bz = bz[0] :: bz.tail := (EqConsGet_0Tail.GtLength_0 h).symm
  have h_X : bz ++ [m, k] = bz[0] :: bz.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) h_bz
  have h_Y : bz ++ [k, n] = bz[0] :: bz.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) h_bz
  let X' := cast (congrArg (NDArray α) h_X) X
  let Y' := cast (congrArg (NDArray α) h_Y) Y
  have h_i : i < (X.bmm Y).length := by
    rw [LengthBmm.eq.Length.ndarray]
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by simp)]
    grind
  (X.bmm Y)[i]'h_i ≃ X'[i].bmm Y'[i] := by
-- proof
  intros h_bz h_X h_Y X' Y' h_i
  exact GetBmm.as.BmmGetS.of.Eq.ndarray h_bz X Y i


-- created on 2026-07-19
-- updated on 2026-12-24
