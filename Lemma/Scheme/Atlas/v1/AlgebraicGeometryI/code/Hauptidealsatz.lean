import Mathlib
import Initialize.Tactic.Attr.Basic
open scoped nonZeroDivisors


/--
[dim_quotient_ge_dim_minus_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Hauptidealsatz.lean)
-/
@[path]
private lemma dim_quotient_ge_dim_minus_one
  [CommRing R]
  [IsDomain R]
  {g : R}
-- given
  (hg : g ≠ 0) :
-- imply
  ringKrullDim (R ⧸ Ideal.span {g}) + 1 ≤ ringKrullDim R :=
-- proof
  ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hg)

/--
[height_eq_one_of_mem_minimalPrimes_principal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Hauptidealsatz.lean)
-/
@[path]
private lemma height_eq_one_of_mem_minimalPrimes_principal
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  {g : R}
  {p : Ideal R}
  [p.IsPrime]
-- given
  (hg : g ≠ 0)
  (_hg_unit : ¬IsUnit g)
  (hp : p ∈ (Ideal.span {g}).minimalPrimes) :
-- imply
  p.height = 1 := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
