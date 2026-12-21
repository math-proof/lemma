import Def.Nat.WeierstrassCurveRat.Int.Int
import Initialize.Tactic.Attr.Basic


/--
Ported from [FreyPackage.freyCurve_discriminant](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_freyCurve_discriminant.lean).
-/
@[path]
private lemma main
  {a b c : ℤ} {p : ℕ}
-- given
  (H : a ^ p + b ^ p = c ^ p) :
-- imply
  (p.freyCurve a b).Δ = (a * b * c) ^ (2 * p) / 2 ^ 8 := by
-- proof
  have h : (c : ℚ) ^ p = (a : ℚ) ^ p + (b : ℚ) ^ p := by
    exact_mod_cast H.symm
  rw [mul_comm 2 p, pow_mul, mul_pow, mul_pow, h]
  simp only [Nat.freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring


-- created on 2026-12-21
