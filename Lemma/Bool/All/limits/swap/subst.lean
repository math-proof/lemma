import Initialize.Tactic.Attr.Basic
import Lemma.Bool.All.limits.domain_defined


@[path]
private lemma main
  {A : Set ι}
  {s : ι → Set κ}
  {f : κ → ι → Prop} :
-- imply
  (∀ j ∈ A, ∀ i ∈ s j, f i j) ↔ ∀ i ∈ A, ∀ j ∈ s i, f j i :=
-- proof
  Iff.rfl




-- created on 2023-11-11
-- updated on 2026-11-24
