import Lemma.Set.Any.Any
open Bool Set


@[path]
private lemma main
  {f : ℤ → Prop}
  {a b : ℤ} :
-- imply
  (∃ i ∈ Set.Ico a b, f i) ↔ ∃ i ∈ Set.Ico (1 - b) (1 - a), f (-i) :=
-- proof
  ⟨Any.Any, Any.Any.given⟩


-- created on 2019-02-19
-- updated on 2026-12-14
