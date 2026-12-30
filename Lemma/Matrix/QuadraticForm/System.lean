module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.LinearAlgebra.QuadraticForm.System
open QuadraticForm
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[systemOrthogonalSum_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/QuadraticForm/System.lean)
-/
@[path]
private lemma main
  [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  {Q : ι → QuadraticForm R M}
  {Q' : ι → QuadraticForm R N}
  {i : ι}
  {x : M × N} :
-- imply
  systemOrthogonalSum Q Q' i x = Q i x.1 + Q' i x.2 := by
-- proof
  simp [systemOrthogonalSum]


/--
[systemOrthogonalSum_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/QuadraticForm/System.lean)
-/
public abbrev QuadraticForm.systemOrthogonalSum_apply := @_root_.main


/--
[systemOrthogonalSum_inl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/QuadraticForm/System.lean)
-/
@[path]
private lemma systemOrthogonalSum_inl_path
  [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  {Q : ι → QuadraticForm R M}
  {Q' : ι → QuadraticForm R N}
  {i : ι}
  {x : M} :
-- imply
  systemOrthogonalSum Q Q' i (x, 0) = Q i x := by
-- proof
  simp [systemOrthogonalSum]


/--
[systemOrthogonalSum_inl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/QuadraticForm/System.lean)
-/
public abbrev QuadraticForm.systemOrthogonalSum_inl := @_root_.systemOrthogonalSum_inl_path


/--
[systemOrthogonalSum_inr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/QuadraticForm/System.lean)
-/
@[path]
private lemma systemOrthogonalSum_inr_path
  [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
  {Q : ι → QuadraticForm R M}
  {Q' : ι → QuadraticForm R N}
  {i : ι}
  {y : N} :
-- imply
  systemOrthogonalSum Q Q' i (0, y) = Q' i y := by
-- proof
  simp [systemOrthogonalSum]


-- created on 2026-10-20
-- updated on 2026-12-30