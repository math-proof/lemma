import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {x y d : ℤ}
-- given
  (h₀ : d ≠ 0)
  (h : (x + y) % d = x % d) :
-- imply
  y % d = 0 := by
-- proof
  rwa [Int.emod_eq_emod_iff_emod_sub_eq_zero, add_sub_cancel_left] at h


-- created on 2026-09-06
-- updated on 2026-12-31
