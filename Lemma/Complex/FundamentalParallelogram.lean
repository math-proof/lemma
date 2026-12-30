module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Elliptic.FundamentalParallelogram
open PeriodPair
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[FundamentalParallelogram](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/FundamentalParallelogram.lean)
-/
@[path]
private lemma main
-- given
  (L : PeriodPair) :
-- imply
  L.fundamentalParallelogram 0 = ZSpan.fundamentalDomain L.basis :=
-- proof
  fundamentalParallelogram_zero L


/--
[FundamentalParallelogram](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/FundamentalParallelogram.lean)
-/
public abbrev fundamentalParallelogram_zero_eq := @_root_.main


/--
[FundamentalParallelogram](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/FundamentalParallelogram.lean)
-/
@[path]
private lemma basis_repr_omega_eq_path
-- given
  (L : PeriodPair)
  (t₁ t₂ : ℝ)
  (i : Fin 2) :
-- imply
  L.basis.repr (t₁ • L.ω₁ + t₂ • L.ω₂) i = ![t₁, t₂] i :=
-- proof
  basis_repr_omega L t₁ t₂ i


/--
[FundamentalParallelogram](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/FundamentalParallelogram.lean)
-/
public abbrev basis_repr_omega_eq := @_root_.basis_repr_omega_eq_path


/--
[FundamentalParallelogram](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Elliptic/FundamentalParallelogram.lean)
-/
@[path]
private lemma mem_fundamentalParallelogram_iff_eq_path
-- given
  (L : PeriodPair)
  (α z : ℂ) :
-- imply
  z ∈ L.fundamentalParallelogram α ↔
    ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < 1 ∧ 0 ≤ t₂ ∧ t₂ < 1 ∧
      z = α + t₁ • L.ω₁ + t₂ • L.ω₂ :=
-- proof
  mem_fundamentalParallelogram_iff L


-- created on 2026-10-11
-- updated on 2026-12-30