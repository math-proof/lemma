module
public import Def.Probability.Expectation
@[expose] public section
open Lean


/-- Right-nested `JointRandomSymbol` chain of `Expectation.asRV` binders:
`#[x,y,z]` ↦ `JointRandomSymbol (Expectation.asRV x) (JointRandomSymbol (Expectation.asRV y) (Expectation.asRV z))`.
One element returns `Expectation.asRV y` (ordinary RV or flipped process path). -/
meta partial def Expectation.Macro.mkRestJoint (ys : Array Syntax) : MacroM Term := do
  match ys.toList with
  | [] => Macro.throwError "𝔼[…](…) requires at least one random variable in this slot"
  | [y] =>
    let y : Term := ⟨y⟩
    `(Expectation.asRV $y)
  | y :: rest =>
    let y : Term := ⟨y⟩
    let tail ← Expectation.Macro.mkRestJoint rest.toArray
    `(JointRandomSymbol (Expectation.asRV $y) $tail)

/-- Right-nested `JointRandomSymbol` chain of arbitrary conditioning terms (no `asRV`):
`#[y, z, w]` ↦ `JointRandomSymbol y (JointRandomSymbol z w)`; one term is returned bare. -/
meta partial def Expectation.Macro.mkJointTerms (ys : Array Syntax) : MacroM Term := do
  match ys.toList with
  | [] => Macro.throwError "𝔼[…](… | …) requires at least one conditioning term"
  | [y] => pure ⟨y⟩
  | y :: rest =>
    let y : Term := ⟨y⟩
    let tail ← Expectation.Macro.mkJointTerms rest.toArray
    `(JointRandomSymbol $y $tail)

/-- Right-nested `JointRandomSymbol` chain: `#[x,y,z]` ↦ `JointRandomSymbol x (JointRandomSymbol y z)`. -/
meta partial def Probability.Macro.mkJointRV (ts : Array Syntax) : MacroM Term := do
  match ts.toList with
  | [] => Macro.throwError "ℙ[π](…) requires at least one factor"
  | [t] => pure ⟨t⟩
  | t :: rest =>
    let t : Term := ⟨t⟩
    let tail ← Probability.Macro.mkJointRV rest.toArray
    `(JointRandomSymbol $t $tail)

/-- Right-nested product of values: `#[a,b,c]` ↦ `(a, (b, c))`. -/
meta def Probability.Macro.mkProd (ts : Array Syntax) : MacroM Term := do
  if ts.isEmpty then Macro.throwError "ℙ[π](…) requires at least one factor"
  Lean.Elab.Term.mkPairs (ts.map fun t => ⟨t⟩)
