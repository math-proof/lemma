import Lemma.Finset.Sum.All_Eq
open Finset


@[path]
private lemma main
  [AddCommMonoid α]
  {s : Finset ι}
  {x : ι → α}
  {a : α}
-- given
  (h : ∀ i ∈ s, x i = a) :
-- imply
  ∑ i ∈ s, x i = s.card • a := by
-- proof
  let y (_ : ι) : α := a
  have := Sum.All_Eq (y := y) h
  simp [y] at this
  assumption


-- created on 2025-04-26
-- updated on 2026-12-30
