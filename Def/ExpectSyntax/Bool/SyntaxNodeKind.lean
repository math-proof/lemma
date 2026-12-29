module
@[expose] public section
open Lean


/-- Recognize ordinary and probability-specific indexing syntax. -/
meta def ExpectSyntax.isGetElemKind (k : SyntaxNodeKind) : Bool :=
  k == `«term__[_]» || k == `ProbabilityTheory.«term__[_]»
