module
public import Mathlib
public import Theorem.Analysis.Misc.UnitsSystem.Part23
public import Mathlib.Algebra.Group.MinimalAxioms
public import Theorem.Analysis.Misc.SI.Part2
public import Instance.AddGroup.SI_dimensions
public import Instance.AddCommGroup.SI_dimensions
public import Instance.SMul.Rat.SI_dimensions
public import Instance.Module.Rat.SI_dimensions


public section

abbrev SI : UnitsSystem := {
  Dimensions := SI_dimensions
  addCommGroup := SI_dimensions.instAddCommGroup
}

