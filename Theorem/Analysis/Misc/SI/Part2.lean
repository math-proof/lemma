module
public import Mathlib
public import Theorem.Analysis.Misc.UnitsSystem.Part23
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Misc.SI
public import Instance.Add.SI_dimensions
public import Instance.Neg.SI_dimensions


public section

@[simp]
theorem Rat.neg_eq (q:ℚ) : Rat.neg q = -q := rfl

theorem Rat.add_eq (q r:ℚ) : Rat.add q r = q + r := rfl

