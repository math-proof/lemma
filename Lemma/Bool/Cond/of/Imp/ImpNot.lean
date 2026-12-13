import Lemma.Bool.Or_Not
import Lemma.Real.GtDiv1_0.ImpNe_0GtDiv1.Ne_0
open Bool Real


@[path]
private lemma main
  {p q : Prop}
-- given
  (h₀ : p → q)
  (h₁ : ¬p → q) :
-- imply
  q :=
-- proof
  Classical.byCases h₀ h₁


-- created on 2018-05-07
-- updated on 2026-12-14
