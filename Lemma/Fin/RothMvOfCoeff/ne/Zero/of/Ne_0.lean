module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Vector.EqCoeffRothMvOfCoeff_RothBoxIndex.RothBox.RothCoeff
open MathlibExt.NumberTheory.RothAuxiliary
open Fin Vector
public section


@[path]
private lemma main
  {m : ℕ} {r : Fin m → ℕ} {c : RothCoeff r}
-- given
  (hc : c ≠ 0) :
-- imply
  rothMvOfCoeff c ≠ 0 := by
-- proof
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
  intro hzero
  have := congrArg (fun P : MvPolynomial (Fin m) ℤ ↦ P.coeff (rothBoxIndex j)) hzero
  rw [EqCoeffRothMvOfCoeff_RothBoxIndex.RothBox.RothCoeff, AddMonoidAlgebra.coeff_zero] at this
  exact hj this


-- created on 2026-10-21
-- updated on 2026-11-29
