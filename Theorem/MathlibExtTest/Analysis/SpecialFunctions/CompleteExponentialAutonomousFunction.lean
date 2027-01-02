/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/Analysis/SpecialFunctions/CompleteExponentialAutonomousFunction.lean -/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Theorem.Analysis.SpecialFunctions.CompleteExponentialAutonomousFunction
public import Def.MetaMathlibExt.FunctionNatComplex.FunctionFin_Complex.Complex.Lt0.Nat

public section

namespace MetaMathlibExt

example (x : ℕ → ℂ) : completeBellPolynomial 0 x = 1 := by
  rw [completeBellPolynomial_zero]

example (x : ℕ → ℂ) : completeBellPolynomial 1 x = x 0 := by
  rw [completeBellPolynomial_one]

example (x : ℕ → ℂ) : completeBellPolynomial 2 x = x 0 ^ 2 + x 1 := by
  rw [completeBellPolynomial_two]

example (a : ℂ) (x : Fin 1 → ℂ) :
    completeExponentialAutonomousFunction 1 (by decide) a x 0 = x 0 := by
  rw [completeExponentialAutonomousFunction, Nat.strongRecOn_eq]
  simp

example (a : ℂ) (x : Fin 1 → ℂ) :
    completeExponentialAutonomousFunction 1 (by decide) a x 1 =
      a * Complex.exp (x 0) := by
  rw [completeExponentialAutonomousFunction, Nat.strongRecOn_eq]
  simp

example (a : ℂ) (x : Fin 1 → ℂ) :
    completeExponentialAutonomousFunction 1 (by decide) a x 2 =
      (a * Complex.exp (x 0)) ^ 2 := by
  rw [completeExponentialAutonomousFunction, Nat.strongRecOn_eq]
  norm_num
  rw [Nat.strongRecOn_eq]
  simp
  ring

end MetaMathlibExt
