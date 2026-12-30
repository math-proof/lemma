/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/FiniteFieldArith.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.FieldTheory.Perfect
@[expose] public section
open scoped Polynomial


namespace FiniteFieldArith.Polynomial

open Classical
variable (intMulCost : ℕ → ℕ)
section
variable {k : Type*} [Field k]
/-- Distinct-degree factorization specification (step 2 of Algorithm 3.47):
`f` factors as `∏ h_j` where each `h_j` is a (possibly trivial) squarefree
product of irreducibles all of degree `j+1`, and the `h_j` are pairwise coprime. -/
structure IsDistinctDegreeFactorization (f : k[X]) (d : ℕ) (hs : Fin d → k[X]) : Prop where
  prod_eq : f = ∏ i : Fin d, hs i
  irred_deg : ∀ (j : Fin d) (g : k[X]), Irreducible g → g ∣ hs j → g.natDegree = j.val + 1
  squarefree : ∀ j : Fin d, hs j = 1 ∨ Squarefree (hs j)
  coprime : ∀ i j : Fin d, i ≠ j → IsCoprime (hs i) (hs j)
end

end FiniteFieldArith.Polynomial
