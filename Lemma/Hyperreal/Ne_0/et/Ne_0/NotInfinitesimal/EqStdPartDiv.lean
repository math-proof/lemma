import Lemma.Hyperreal.Infinitesimal.Infinitesimal.StDiv.ne.Zero
import Lemma.Hyperreal.Ne_0.NotInfinitesimal
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_st : stdPart (a / b) = 1)
  (h_a : ¬a → 0) :
-- imply
  a ≠ 0 ∧ b ≠ 0 := by
-- proof
  refine ⟨Ne_0.NotInfinitesimal h_a, Ne_0.NotInfinitesimal ?_⟩
  exact NotInfinitesimal.NotInfinitesimal.StDiv.ne.Zero (h_st.trans_ne one_ne_zero) h_a


-- created on 2025-12-18
-- updated on 2027-01-01
