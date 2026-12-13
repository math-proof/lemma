import Lemma.Set.All.All
open Bool Set


@[path]
private lemma main
  {f : ℤ → Prop}
  {a b : ℤ} :
-- imply
  (∀ i ∈ Set.Ico a b, f i) ↔ ∀ i ∈ Set.Ico (1 - b) (1 - a), f (-i) :=
-- proof
  ⟨All.All, All.All.given⟩


-- created on 2018-12-19
-- updated on 2026-12-13
