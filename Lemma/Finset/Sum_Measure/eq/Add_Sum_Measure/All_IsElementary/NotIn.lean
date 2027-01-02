import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part15
import Abbrev.Prop.SetEuclideanSpace'
open BoundedInterval Pointwise IsElementary Classical


/--
[IsElementary.sum_insert_split](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d:ℕ}
  {a: Set (EuclideanSpace' d)}
  {S': Finset (Set (EuclideanSpace' d))}
-- given
  (h₁ : a ∉ S')
  (h₀: ∀ E ∈ insert a S', IsElementary E) :
-- imply
  ∑ E:(insert a S' : Finset (Set (EuclideanSpace' d))), (h₀ E.val E.property).measure =
    (h₀ a (Finset.mem_insert_self _ _)).measure +
    ∑ E:S', (h₀ E.val (Finset.mem_insert_of_mem E.property)).measure :=
-- proof
  IsElementary.sum_insert_split h₁ h₀


-- created on 2026-10-22
-- updated on 2026-12-30
