import Lemma.Vector.EqGet0_0
open Vector


@[path]
private lemma main
  [Zero α]
  {a : List.Vector α n}
-- given
  (h : ∀ i, a.get i = 0) :
-- imply
  a = 0 := by
-- proof
  ext i
  simp_all [EqGet0_0.fin]

@[path]
private lemma Fun
  [Zero α]
  {a : Fin n → α}
-- given
  (h : ∀ i : Fin n, a[i] = 0) :
-- imply
  a = 0 := by
-- proof
  ext i
  exact h i


-- created on 2025-09-24
-- updated on 2026-12-02
