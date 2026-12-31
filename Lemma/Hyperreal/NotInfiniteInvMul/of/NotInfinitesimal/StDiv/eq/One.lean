import Lemma.Hyperreal.Infinite.Infinite.StDiv.ne.Zero
import Lemma.Hyperreal.Infinitesimal.Infinitesimal.StDiv.ne.Zero
import Lemma.Hyperreal.InfiniteMul.Infinite.Infinite
import Lemma.Hyperreal.NotInfiniteInv.of.Infinite
import Lemma.Hyperreal.Infinitesimal.InfinitesimalMul.NotInfinitesimal
open Hyperreal ArchimedeanClass


@[path]
private lemma main
  {a b : ℝ*}
-- given
  (h_st : stdPart (a / b) = 1)
  (h_a : ¬a → 0) :
-- imply
  ¬(a * b)⁻¹ → ∞ := by
-- proof
  apply NotInfiniteInv.of.NotInfinitesimal
  apply NotInfinitesimalMul.NotInfinitesimal.NotInfinitesimal h_a
  exact NotInfinitesimal.NotInfinitesimal.StDiv.ne.Zero (h_st.trans_ne one_ne_zero) h_a


-- created on 2025-12-18
-- updated on 2026-12-31
