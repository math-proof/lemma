import Initialize.Tactic.Attr.Basic
import Lemma.Bool.All_ImpNotS.All_Function
import Lemma.Nat.All.All.Le
import Lemma.Nat.All.All
import Lemma.Set.All.All
open Bool Nat Set


@[path]
private lemma subst
  {A : Set ι}
  {n : ι → ℕ}
  {p : ι → ℕ → Prop}
-- given
  (h : ∀ i ∈ A, ∀ x < n i + 1, p i x) :
-- imply
  ∀ i ∈ A, p i (n i) :=
-- proof
  fun i hi => h i hi (n i) (Nat.lt_succ_self _)


-- created on 2024-06-25
-- updated on 2026-12-13
