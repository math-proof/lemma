import Initialize.Tactic.Attr.Basic


@[path]
private lemma split
-- given
  (h : p → q) :
-- imply
  (p ∧ c → q) ∧ (p ∧ ¬c → q) :=
-- proof
  ⟨fun hp => h hp.1, fun hp => h hp.1⟩

@[path]
private lemma imp_of_and_not_split
  {p q c : Prop}
-- given
  (h : p → q) :
-- imply
  (p ∧ c → q) ∧ (p ∧ ¬c → q) :=
-- proof
  ⟨fun hpc => h hpc.1, fun hpc => h hpc.1⟩


-- created on 2023-04-25
-- updated on 2026-12-13
