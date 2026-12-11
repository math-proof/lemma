import Lemma.Vector.EqFlattenSplitAt
import Instance.HEqual.FunctionFin.FunctionFin
open Vector Bool


@[path]
private lemma main
  {s s' : List ℕ}
  {a : List.Vector α s.prod}
  {b : List.Vector α s'.prod}
-- given
  (h : a ≃ b)
  (d : ℕ) :
-- imply
  (a.splitAt d).flatten ≃ (b.splitAt d).flatten := by
-- proof
  simp [SEq] at h ⊢
  unfold List.Vector.splitAt
  simp [EqFlattenUnflatten]
  simp_all

@[path]
private lemma Fun
  {s s' : List ℕ}
  {a : Fin s.prod → α}
  {b : Fin s'.prod → α}
-- given
  (h : a ＝ b)
  (d : ℕ) :
-- imply
  Function.flatten (a.splitAt d) ＝ Function.flatten (b.splitAt d) := by
-- proof
  have ha := EqFlattenSplitAt.fun a d
  have hb := EqFlattenSplitAt.fun b d
  have h_eq : s.prod = s'.prod := h.1
  constructor
  · exact ha.1.trans (h_eq.trans hb.1.symm)
  · exact ha.2.trans (h.2.trans hb.2.symm)


-- created on 2025-07-15
-- updated on 2026-12-09
