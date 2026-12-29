module
@[expose] public section
open Lean


/-- Syntax kind of `a[t]` (GetElem). Not `Array.«term__[_:]»` (`a[t:]`).
Under `open ProbabilityTheory`, Lean wraps GetElem in a `choice` node whose
alternatives include `ProbabilityTheory.«term__[_]»` as well as `«term__[_]»`. -/
meta def Expectation.Macro.isGetElemKind (k : SyntaxNodeKind) : Bool :=
  k == `«term__[_]» || k == `ProbabilityTheory.«term__[_]»
