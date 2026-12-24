import Lemma.Tensor.Eq.is.All_EqGetS
import Lemma.Tensor.GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length
open Tensor Bool


@[path]
private lemma main
-- given
  (h : s.length > d)
  (f : Fin n → Tensor α s)
  (i : Fin s[d]) :
-- imply
  ([k < n] f[k]).select ⟨d + 1, by simpa⟩ i = [k < n] f[k].select ⟨d, h⟩ i := by
-- proof
  apply Eq.of.All_EqGetS
  intro k
  conv_rhs => rw [EqGetStack (fun j : Fin n => f[j].select ⟨d, h⟩ i) k]
  apply Eq.of.SEq
  have := GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length (i := i) (j := k) (d := d) (by grind) (by simp) (by simp) ([k < n] f[k])
  apply this.trans
  erw [EqGetStack.fin]
  rfl

@[path]
private lemma ndarray
-- given
  (h : s.length > d)
  (f : Fin n → NDArray α s)
  (i : Fin s[d]) :
-- imply
  ([k : n] f[k]).select ⟨d + 1, by simpa⟩ i = [k : n] f[k].select ⟨d, h⟩ i := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro k
  conv_rhs => erw [EqGetStack.ndarray (fun j : Fin n => f[j].select ⟨d, h⟩ i) k]
  dsimp only
  apply Eq.of.SEq
  have := GetSelect.as.SelectGet.of.GtGet_0.GtGet_Add_1.LtAdd_1Length.ndarray (i := i) (j := k) (d := d) (by grind) (by simp) (by simp) ([k : n] f[k])
  apply this.trans
  have hk : (([k : n] f[k]).get ⟨k, by simp [NDArray.length]⟩) = f[k] := by
    change ([k : n] f[k])[k] = f[k]
    exact EqGetStack.ndarray (fun j : Fin n => f[j]) k
  rw [hk]
  rfl


-- created on 2025-11-11
-- updated on 2026-12-24
