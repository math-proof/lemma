import Initialize.Tactic.Attr.Basic
open scoped Matrix
open Matrix


@[path]
private lemma main
  [Fintype n]
  [CommSemiring R]
  {W : Matrix n n R}
  {x y : n → R}
-- given
  (h : Wᵀ = W) :
-- imply
  x ⬝ᵥ W *ᵥ y = y ⬝ᵥ W *ᵥ x := by
-- proof
  simpa [h] using dotProduct_transpose_mulVec W x y


-- created on 2021-01-04
-- updated on 2026-12-27
