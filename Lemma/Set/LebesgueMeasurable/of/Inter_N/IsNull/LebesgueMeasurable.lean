import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_2_1.Part15
import Def.Analysis.MeasureTheory.Section_1_2_2
import Abbrev.Prop.SetEuclideanSpace'
open LebesgueMeasurable


/--
[LebesgueMeasurable.of_ae_eq](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_2_2.lean)
-/
@[path]
private lemma main
  {d : ℕ}
  {A B N : Set (EuclideanSpace' d)}
-- given
  (hB : LebesgueMeasurable B)
  (hN : IsNull N)
  (h_eq : A ∩ Nᶜ = B ∩ Nᶜ) :
-- imply
  LebesgueMeasurable A :=
-- proof
  LebesgueMeasurable.of_ae_eq hB hN h_eq


-- created on 2026-10-22
