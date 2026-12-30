module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Matrix
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[weak_duality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/LP/WeakDuality.lean)
-/
@[path]
private lemma main
  {m n : ℕ}
  {A : Matrix (Fin m) (Fin n) ℝ}
  {b : Fin m → ℝ}
  {c : Fin n → ℝ}
  {x : Fin n → ℝ}
  {y : Fin m → ℝ}
-- given
  (hAx : A *ᵥ x ≤ b)
  (hx : 0 ≤ x)
  (hATy : Aᵀ *ᵥ y ≥ c)
  (hy : 0 ≤ y) :
-- imply
  dotProduct c x ≤ dotProduct b y := by
-- proof
  calc dotProduct c x
    ≤ dotProduct (Aᵀ *ᵥ y) x := dotProduct_le_dotProduct_of_nonneg_right hATy hx
    _ = dotProduct y (A *ᵥ x) := by
      rw [dotProduct_comm (Aᵀ *ᵥ y) x, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        dotProduct_comm]
    _ ≤ dotProduct y b := dotProduct_le_dotProduct_of_nonneg_left hAx hy
    _ = dotProduct b y := dotProduct_comm y b


-- created on 2026-10-23
-- updated on 2026-12-30