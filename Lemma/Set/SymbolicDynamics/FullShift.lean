module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Dynamics.SymbolicDynamics.FullShift
open SymbolicDynamics.FullShift
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[unitShift_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
@[path]
private lemma main
  {N : ℕ}
  {x : FullShiftSpace N}
  {i : ℤ} :
-- imply
  unitShift N x i = x (1 + i) :=
-- proof
  rfl


/--
[unitShift_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
public abbrev SymbolicDynamics.FullShift.unitShift_apply := @_root_.main


/--
[shiftHomeomorph_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
@[path]
private lemma shiftHomeomorph_apply_path
  {N : ℕ}
  {x : FullShiftSpace N} :
-- imply
  shiftHomeomorph N x = unitShift N x :=
-- proof
  rfl


/--
[shiftHomeomorph_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
public abbrev SymbolicDynamics.FullShift.shiftHomeomorph_apply := @_root_.shiftHomeomorph_apply_path


/--
[shiftHomeomorph_symm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
@[path]
private lemma shiftHomeomorph_symm_apply_path
  {N : ℕ}
  {x : FullShiftSpace N}
  {i : ℤ} :
-- imply
  (shiftHomeomorph N).symm x i = x (-1 + i) :=
-- proof
  rfl


/--
[shiftHomeomorph_symm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
public abbrev SymbolicDynamics.FullShift.shiftHomeomorph_symm_apply := @_root_.shiftHomeomorph_symm_apply_path


/--
[isOneDimensionalCA_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
@[path]
private lemma isOneDimensionalCA_iff_path
  {N : ℕ}
  {f : FullShiftSpace N → FullShiftSpace N} :
-- imply
  IsOneDimensionalCA N f ↔ Continuous f ∧ Function.Commute f (unitShift N) :=
-- proof
  Iff.rfl


/--
[isOneDimensionalCA_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
public abbrev SymbolicDynamics.FullShift.isOneDimensionalCA_iff := @_root_.isOneDimensionalCA_iff_path


/--
[mem_jointlyPeriodicPoints](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Dynamics/SymbolicDynamics/FullShift.lean)
-/
@[path]
private lemma mem_jointlyPeriodicPoints_path
  {N : ℕ}
  {f : FullShiftSpace N → FullShiftSpace N}
  {x : FullShiftSpace N} :
-- imply
  x ∈ jointlyPeriodicPoints N f ↔
      x ∈ Function.periodicPts f ∧ x ∈ Function.periodicPts (unitShift N) :=
-- proof
  Iff.rfl


-- created on 2026-10-20
-- updated on 2026-12-30