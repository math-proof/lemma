module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
  [PartialOrder α] [MulZeroClass α]
  {a b : α}
-- given
  (h : 0 < a * b) :
-- imply
  a ≠ 0 := by
-- proof
  by_contra h'
  rw [h'] at h
  simp at h

@[path]
private lemma main
  [PartialOrder α] [MulZeroClass α]
  {a b : α}
-- given
  (h : 0 < a * b) :
-- imply
  b ≠ 0 := by
-- proof
  by_contra h'
  rw [h'] at h
  simp at h


-- created on 2024-11-30
-- updated on 2026-12-10
