module
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneExplorationSelector.Part4
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneP2CutResummation.Part3
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneP3Domain
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneExplorationRealization.Part8
@[expose] public section


namespace StatMech.Sharpness

abbrev shb_ExplorationDomain (V : Type*) [Fintype V] [DecidableEq V] :=
  shb_BackboneExplorationDomain V

abbrev shb_ExplorationSegment (V : Type*) [Fintype V] [DecidableEq V] :=
  shb_AmbientSegment V

abbrev shb_ExplorationFiberMass (V : Type*) [Fintype V] [DecidableEq V] :=
  shb_ExplorationDomain V → List (shb_ExplorationSegment V) → ℝ

end StatMech.Sharpness
