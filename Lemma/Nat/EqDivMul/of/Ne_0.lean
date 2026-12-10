module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
  [CommMonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {a : α}
-- given
  (h : a ≠ 0)
  (b : α) :
-- imply
  a * b / a = b := by
-- proof
  apply mul_div_cancel_left₀ b h

@[path]
private lemma main
  [MonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {a : α}
-- given
  (h : a ≠ 0)
  (b : α) :
-- imply
  b * a / a = b := by
-- proof
  apply mul_div_cancel_right₀ b h


-- created on 2024-07-01
-- updated on 2026-12-10
