import Lemma.Complex.EqAdd_Mul_Square_0.is.In_BraceDivS_Mul2.Ne_0
import Lemma.Set.In_Insert.is.Eq.ou.In
open Complex Set


/-!
[Biquadratic (even quartic) formula](https://en.wikipedia.org/wiki/Quartic_equation#Biquadratic_equation)
-/

/--
attribute generated:
- [path](?lemma=Complex.Eq0Add_Pow_4.is.In_FinsetSqrtS_NegSSqrt)
- [comm](?lemma=Complex.In_FinsetSqrtS_NegSSqrt.is.Eq0Add_Pow_4)
- [mp](?lemma=Complex.In_FinsetSqrtS_NegSSqrt.of.Eq0Add_Pow_4)
- [mpr](?lemma=Complex.Eq0Add_Pow_4.of.In_FinsetSqrtS_NegSSqrt)
-/
@[path, comm, mp, mpr]
private lemma main
  {x α γ : ℂ} :
-- imply
  γ + α * x² + x⁴ = 0 ↔
    let Δ := α² - 4 * γ
    x ∈ ({√((√Δ - α) / 2), √((-√Δ - α) / 2), -√((√Δ - α) / 2), -√((-√Δ - α) / 2)} : Set ℂ) := by
-- proof
  extract_lets Δ
  rw [(by ring : γ + α * x² + x⁴ = γ + α * x² + 1 * (x²)²), EqAdd_Mul_Square_0.is.In_BraceDivS_Mul2.Ne_0 (x := x²) one_ne_zero]
  extract_lets Δq
  rw [(by grind : Δq = Δ)]
  rw [(by ring : (-α + √Δ) / (2 * (1 : ℂ)) = (√Δ - α) / 2)]
  rw [(by ring : (-α - √Δ) / (2 * (1 : ℂ)) = (-√Δ - α) / 2)]
  rw [In_Finset.is.OrEqS, EqSquare.is.In_FinsetSqrt_NegSqrt, EqSquare.is.In_FinsetSqrt_NegSqrt]
  rw [In_Finset.is.OrEqS, In_Finset.is.OrEqS, or_assoc, or_left_comm (a := x = -√((√Δ - α) / 2))]
  rw [OrEqS.is.In_Finset, Eq.ou.In.is.In_Insert, Eq.ou.In.is.In_Insert]


-- created on 2018-11-26
-- updated on 2026-12-17
