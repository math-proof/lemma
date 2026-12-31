module
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm]
private lemma main
  {s : List α}
  {i : ℕ}
-- given
  (h : s.length ≤ i) :
-- imply
  s.eraseIdx i = s := by
-- proof
  apply List.eraseIdx_of_length_le h


public alias List.EqEraseIdx.of.LeLength := main


-- created on 2025-06-23
-- updated on 2026-11-29
