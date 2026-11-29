module

public import Mathlib
public import Initialize.Tactic.Attr.Basic

public section


/--
attribute generated:
- [path](?lemma=Nat.Le_Min.is.Le.Le)
- [comm](?lemma=Nat.Le_Min.is.Le.Le)
- [mp](?lemma=Nat.Le_Min.is.Le.Le)
- [mpr](?lemma=Nat.Le_Min.is.Le.Le)
-/
@[comm, mp, mpr]
public theorem Nat.Le_Min.is.Le.Le
  [LinearOrder α]
-- given
  (x a b : α) :
-- imply
  x ≤ a ⊓ b ↔ x ≤ a ∧ x ≤ b := by
-- proof
  constructor <;>
  · 
    intros
    simp_all


-- created on 2025-09-29
