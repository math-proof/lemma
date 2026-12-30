import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [DecidableEq α]
  {s U : Finset α}
  {x : α}
-- given
  (h : x ∈ U \ s) :
-- imply
  x ∈ U :=
-- proof
  (Finset.mem_sdiff.mp h).1


-- created on 2025-12-30
