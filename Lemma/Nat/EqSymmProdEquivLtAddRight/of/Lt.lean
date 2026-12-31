import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part16
open BoundedInterval Pointwise EuclideanSpace'


/--
[EuclideanSpace'.prod_equiv_symm_apply_left](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Section_1_1_1.lean)
-/
@[path]
private lemma main
  {d₁ d₂:ℕ}
  {y : EuclideanSpace' d₁}
  {z : EuclideanSpace' d₂}
  {i : ℕ}
-- given
  (h₀ : i < d₁) :
-- imply
  (EuclideanSpace'.prod_equiv d₁ d₂).symm (y, z) ⟨i, Nat.lt_add_right d₂ h₀⟩ = y ⟨i, h₀⟩ :=
-- proof
  EuclideanSpace'.prod_equiv_symm_apply_left y z h₀


-- created on 2026-10-22
-- updated on 2027-01-01
