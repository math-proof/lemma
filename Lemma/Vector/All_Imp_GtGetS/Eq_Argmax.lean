import Lemma.Vector.All_LeGetS.et.All_ImpAll_LeGetS
import Mathlib.Basic.Real.Basic
open Vector


@[path]
private lemma main
  [NeZero (n : ℕ)]
  {x : Fin n → ℝ}
  {M : Fin n}
-- given
  (h : M = x.Argmax) :
-- imply
  ∀ k : Fin n, (k : ℕ) < (M : ℕ) → x[M] > x[k] := by
-- proof
  subst h
  intro k hk
  obtain ⟨h_max, h_first⟩ := All_LeGetS.et.All_ImpAll_LeGetS x
  by_contra! he
  exact not_le_of_gt (show k < x.Argmax from hk) (h_first k fun j => (h_max j).trans he)


-- created on 2023-11-05
-- updated on 2026-12-23
