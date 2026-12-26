module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part4
public import Instance.AddGroupWithOne.LucasLehmerSeed_X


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

@[simp] theorem lucasLehmerSeed_intCast_fst {s₁ : ℤ} {q : ℕ} (z : ℤ) :
    (z : lucasLehmerSeed_X s₁ q).1 = (z : ZMod q) := rfl

@[simp] theorem lucasLehmerSeed_intCast_snd {s₁ : ℤ} {q : ℕ} (z : ℤ) :
    (z : lucasLehmerSeed_X s₁ q).2 = 0 := rfl

end MetaMathlibExt
