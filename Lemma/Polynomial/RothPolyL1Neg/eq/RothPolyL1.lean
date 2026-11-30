module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary
public import Def.NumberTheory.RothAuxiliary.Part2
open MathlibExt.NumberTheory.RothAuxiliary
open Polynomial
public section


@[path]
private lemma main
  (P : ℤ[X]) :
-- imply
  rothPolyL1 (-P) = rothPolyL1 P := by
-- proof
  classical
  unfold rothPolyL1 rothFinsuppL1
  rw [toFinsupp_neg]
  change ∑ a ∈ (-P.toFinsupp.coeff).support, ((-P.toFinsupp.coeff) a).natAbs =
    ∑ a ∈ P.toFinsupp.coeff.support, (P.toFinsupp.coeff a).natAbs
  rw [Finsupp.support_neg]
  congr with a
  apply Int.natAbs_neg


-- created on 2026-10-21
-- updated on 2026-11-29
