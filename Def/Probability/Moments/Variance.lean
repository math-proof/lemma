module

public import Mathlib.Probability.Independence.Integration
public import Syntax.Term.Var
public import Theorem.Probability.JointRv.AsRV
public import Syntax.Term.Expect_Cond_AndEqS
public import Syntax.Term.Expect_Cond_Joint
public import Syntax.Term.Expect_Cond_Eq
public import Instance.Probability.Moments.Variance
public import Instance.Probability.SymbolicProbability

@[expose] public section

open MeasureTheory


/-- [sympy.Variance]: `Var π x = 𝔼[(x - 𝔼[x])²]`. -/
noncomputable def Var
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) (x : Ω → ℝ) [PSpace π x] : ℝ :=
  Expectation.ofRV π x (fun a : ℝ ↦ (a - Expectation.ofRV π x (fun a : ℝ ↦ a)) ^ 2)

/-- [sympy.Covariance]: `Cov π x y = 𝔼[(x - 𝔼[x]) (y - 𝔼[y])]`, over the joint law of `(x, y)`. -/
noncomputable def Cov
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) (x y : Ω → ℝ) [PSpace π x] [PSpace π y] : ℝ :=
  Expectation.ofRV π (x, y)
    (fun p : ℝ × ℝ ↦ (p.1 - Expectation.ofRV π x (fun a : ℝ ↦ a)) * (p.2 - Expectation.ofRV π y (fun a : ℝ ↦ a)))

