module

public import Initialize.Tactic.Attr.Basic
public import Class.Algebra.ODot

public section


-- Mathlib declares the same symbol as `@[inherit_doc] scoped infixl:100 " ⊙ " => Matrix.hadamard`
-- (Mathlib/LinearAlgebra/Matrix/Hadamard.lean); mirror its priority and spacing.
infixl:100 " ⊙ " => ODot.odot

