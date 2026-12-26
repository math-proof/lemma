module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part3
public import Instance.Monoid.LucasLehmerSeed_X
public import Instance.NatCast.LucasLehmerSeed_X


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/LucasLehmerAcceptableSeed.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# The Lucas-Lehmer test with a general seed

This file proves that the usual Lucas-Lehmer recurrence detects Mersenne primes when its
initial seed satisfies the two classical Jacobi-symbol conditions.
-/
namespace MetaMathlibExt

@[simp] theorem lucasLehmerSeed_natCast_fst {s₁ : ℤ} {q : ℕ} (n : ℕ) :
    (n : lucasLehmerSeed_X s₁ q).1 = (n : ZMod q) := rfl

@[simp] theorem lucasLehmerSeed_natCast_snd {s₁ : ℤ} {q : ℕ} (n : ℕ) :
    (n : lucasLehmerSeed_X s₁ q).2 = 0 := rfl

end MetaMathlibExt
