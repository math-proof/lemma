import Lemma.Tensor.Lt.is.LtDataS
import Lemma.Tensor.Sum.eq.MkListSumData
import Lemma.Vector.Lt.is.All_Lt
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GtSumData_0.is.GtSum_0)
- [comm](?lemma=Tensor.GtSum_0.is.GtSumData_0)
- [mp](?lemma=Tensor.GtSum_0.of.GtSumData_0)
- [mpr](?lemma=Tensor.GtSumData_0.of.GtSum_0)
-/
@[path, comm, mp, mpr]
private lemma main
  [Add α] [Zero α]
  [LT α]
-- given
  (X : Tensor α [n]) :
-- imply
  X.data.sum > 0 ↔ X.sum > 0 := by
-- proof
  rw [Sum.eq.MkListSumData (X := X)]
  constructor
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS, Lt.is.All_Lt]
    intro i
    fin_cases i
    simpa [GetElem.getElem, EqData0'0]
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS, Lt.is.All_Lt] at h
    have := h ⟨0, by simp⟩
    rwa [GetElem.getElem, EqData0'0] at this

@[path, comm, mp, mpr]
private lemma ndarray
  [Add α] [Zero α]
  [LT α]
-- given
  (X : NDArray α [n]) :
-- imply
  (List.ofFn X.data).sum > 0 ↔ X.sum > 0 := by
-- proof
  rw [Sum.eq.MkListSumData.ndarray (X := X)]
  constructor
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS.ndarray]
    intro i
    fin_cases i
    change (0 : α) < (List.ofFn X.data).sum
    exact h
  ·
    intro h
    rw [gt_iff_lt, Lt.is.LtDataS.ndarray] at h
    have h0 := h ⟨0, by simp⟩
    change (0 : α) < (List.ofFn X.data).sum at h0
    exact h0


-- created on 2026-07-29
-- updated on 2026-12-15
