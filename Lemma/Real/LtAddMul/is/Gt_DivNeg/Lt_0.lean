import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a b x : ℝ}
-- given
  (h : a < 0) :
-- imply
  0 > a * x + b ↔ x > -b / a := by
-- proof
  rw [gt_iff_lt (x := x) (y := -b / a), div_lt_iff_of_neg h]
  constructor
  ·
    intro h'
    linarith
  ·
    intro h'
    linarith


-- created on 2023-04-11
-- updated on 2026-12-14
