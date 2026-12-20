import Lemma.Fin.Sum_MulPowNeg1ValAdd.eq.Add_MulPowNeg1
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Fin


/--
[alternating_sum_eq'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/SyzygiesKoszul.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {a : Fin (n + 1) → ℤ}
  {t : ℤ}
  {b : ℕ → ℤ}
-- given
  (h₀ : b 0 = t)
  (h₁ : b (n + 1) = 0)
  (h₂ : ∀ j : Fin (n + 1), a[j] = b j.val + b (j.val + 1)) :
-- imply
  ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * a[j] = t := by
-- proof
  have : ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * a[j] =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.val * (b j.val + b (j.val + 1)) := by
    congr 1
    ext j
    rw [h₂ j]
  rw [this, Sum_MulPowNeg1ValAdd.eq.Add_MulPowNeg1, h₁, mul_zero, add_zero, h₀]


-- created on 2026-10-24
-- updated on 2026-12-20
