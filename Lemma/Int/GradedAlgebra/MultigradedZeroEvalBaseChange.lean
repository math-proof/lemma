module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.RingTheory.GradedAlgebra.MultigradedZeroEvalBaseChange
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[MultigradedFreeModule.baseChange_mem_degreeSpan](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/GradedAlgebra/MultigradedZeroEvalBaseChange.lean)
-/
@[path]
private lemma main
  [Field K] [AddCommGroup F] [Module K F]
  {n : ℕ} [Module (MvPolynomial (Fin n) K) F]
  {free : MultigradedFreeModule K n F ι}
  {α : Fin n →₀ Int}
  {x : F}
-- given
  (hx : x ∈ free.graded.component α) :
-- imply
  letI : Algebra (MvPolynomial (Fin n) K) K := zeroEval.toAlgebra;
  (1 ⊗ₜ[MvPolynomial (Fin n) K] x : TensorProduct (MvPolynomial (Fin n) K) K F) ∈
    Submodule.span K {y | ∃ j : ι, free.degree j = α ∧ y = free.basis.baseChange K j} := by
-- proof
  exact MetaMathlibExt.MultigradedFreeModule.baseChange_mem_degreeSpan free α hx


-- created on 2026-10-20
-- updated on 2026-12-30