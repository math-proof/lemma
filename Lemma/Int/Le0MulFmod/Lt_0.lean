import Lemma.Int.GeMul.Lt_0.Le_0
import Lemma.Int.LeFmod.Lt_0
open Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : d < 0) :
-- imply
  0 ≤ n.fmod d * d := by
-- proof
  have := LeFmod.Lt_0 h n
  apply GeMul.Lt_0.Le_0 this h


-- created on 2025-03-23
-- updated on 2026-12-31
