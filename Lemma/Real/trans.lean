import Mathlib
import Lemma.Real.IffIsModuleTopologyEq_ModuleTopology
import Lemma.Real.moduleTopology_trans
open ContinuousMap


@[path]
private lemma main
  [CommRing R]
  [TopologicalSpace R]
  [CommRing S]
  [TopologicalSpace S]
  [Algebra R S]
  [AddCommGroup M]
  [Module R M]
  [Module S M]
  [IsScalarTower R S M]
  [IsTopologicalRing R]
  [Module.Finite R S]
  [IsModuleTopology R S]
  [TopologicalSpace M] :
-- imply
  IsModuleTopology R M ↔ IsModuleTopology S M := by
-- proof
  rw [Real.IffIsModuleTopologyEq_ModuleTopology, Real.IffIsModuleTopologyEq_ModuleTopology]
  rw [Real.moduleTopology_trans (R := R) (S := S) (M := M)]


-- created on 2026-11-13
-- updated on 2026-11-14
