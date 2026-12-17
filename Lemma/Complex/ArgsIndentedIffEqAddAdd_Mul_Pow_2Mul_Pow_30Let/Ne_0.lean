import Lemma.Complex.Eq0Add_Pow_3.is.In_Finset_SubSAddMulS
open Complex


/--
attribute generated:
- [path](?lemma=Complex.ArgsIndentedIffEqAddAdd_Mul_Pow_2Mul_Pow_30Let.Ne_0)
- [comm](?lemma=Complex.ArgsIndentedIffEqAddAdd_Mul_Pow_2Mul_Pow_30Let.Ne_0.comm)
- [mp](?lemma=Complex.ArgsIndentedImp_EqAddAdd_Mul_Pow_2Mul_Pow_30Let.Ne_0)
- [mpr](?lemma=Complex.ArgsIndentedImpEqAddAdd_Mul_Pow_2Mul_Pow_30Let.Ne_0)
-/
@[path, comm, mp, mpr]
private lemma main
  {x a b c d : ℂ}
-- given
  (h_a : a ≠ 0) :
-- imply
  d + c * x + b * x² + a * x³ = 0 ↔
    let a' := b / a
    let b' := c / a
    let c' := d / a
    let p := b' - a'² / 3
    let q := 2 * a'³ / 27 - a' * b' / 3 + c'
    let δ := 4 * p³ / 27 + q²
    let A := ∛((-q + √δ) / 2)
    let B := ∛((-q - √δ) / 2)
    let ω := (I * (2 * π / 3)).exp
    let k := ⌈3 * arg (-p) / (2 * π) - 1 / 2⌉ - ⌈3 * arg (A * B) / (2 * π) - 1 / 2⌉
    x ∈ ({A * ω ^ k + B - a' / 3, A * ω ^ (k - 1) + B * ω - a' / 3, A * ω ^ (k + 1) + B * ~ω - a' / 3} : Set ℂ) :=
-- proof
  have := h_a
  Iff.trans (by grind) Eq0Add_Pow_3.is.In_Finset_SubSAddMulS


-- created on 2018-11-25
-- updated on 2026-12-17
