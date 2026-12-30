import Lemma.Finset.Eq.In.In.In_Conditionset
open Finset Stirling.conditionset


@[path]
private lemma main
  {n k : ℕ}
  {x : Fin k → Finset ℕ}
-- given
  (h_x : x ∈ Stirling.conditionset n k) :
-- imply
  x.Injective := by
-- proof
  intro i j h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (h_x.2.2 i)
  exact Eq.In.In.In_Conditionset h_x ha (h ▸ ha)


-- created on 2026-10-07
