import Lemma.Hyperreal.Infinitesimal0
open Hyperreal


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : ¬x → 0) :
-- imply
  x ≠ 0 := by
-- proof
  contrapose! h
  subst h
  apply Infinitesimal0


-- created on 2025-12-17
-- updated on 2027-01-01
