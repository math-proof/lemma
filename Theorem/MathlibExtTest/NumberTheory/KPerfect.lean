/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/KPerfect.lean -/
module

public import Instance.NumberTheory.KPerfect
public import Lemma.Nat.KPerfect

public section

example : Nat.IsKPerfect 2 6 := by
  rw [Nat.IsKPerfect]
  decide

example : Nat.IsKPerfect 3 120 := by
  rw [Nat.IsKPerfect]
  decide

example : ¬Nat.IsKPerfect 2 0 := by
  simp [Nat.IsKPerfect]

example : ¬Nat.IsKPerfect 0 6 := by
  rw [Nat.IsKPerfect]
  decide

example {k n : ℕ} (h : Nat.IsKPerfect k n) : 0 < k :=
  Nat.KPerfect.pos_k h

example (n : ℕ) : Nat.IsKPerfect 2 n ↔ n.Perfect :=
  Nat.KPerfect (n := n)

