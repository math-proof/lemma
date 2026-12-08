module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.GeSub.of.Ge_Add.left)
-/
@[path]
private lemma main
  {a b c : ℕ}
  (h : a ≥ b + c) :
  a - b ≥ c := by
  rw [ge_iff_le] at h ⊢
  have hb : b ≤ a := Nat.le_trans (Nat.le_add_right b c) h
  exact (Nat.le_sub_iff_add_le hb).mpr (by rw [Nat.add_comm]; exact h)


-- created on 2025-06-21
-- updated on 2026-12-08
