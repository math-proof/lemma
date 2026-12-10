module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
  [Mul α]
  {x y : α}
-- given
  (h : x = y)
  (d : α) :
-- imply
  d * x = d * y := by
-- proof
  rw [h]

@[path]
private lemma main
  [Mul α]
  {x y : α}
-- given
  (h : x = y)
  (d : α) :
-- imply
  x * d = y * d := by
-- proof
  rw [h]


-- created on 2019-05-02
-- updated on 2026-12-10
