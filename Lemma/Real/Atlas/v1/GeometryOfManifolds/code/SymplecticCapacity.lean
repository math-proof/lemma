module
public import Initialize.Tactic.Attr.Basic
public import Notation.Algebra.Power
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticCapacity
open DifferentialFormSpace


/--
[SymplecticCapacity.cap_eq_ball_capacity_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticCapacity.lean)
-/
@[path]
private lemma main
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {S : SymplecticManifold Ω VF} [hBall : IsSymplecticBall S]
  {c : SymplecticCapacity Ω VF} :
-- imply
  c.cap S = hBall.capacity_val := by
-- proof
  rw [hBall.capacity_eq]
  exact c.normalization_ball S

/--
[SymplecticCapacity.cap_eq_cylinder_capacity_val](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticCapacity.lean)
-/
@[path]
private lemma cap_eq_cylinder_capacity_val
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {S : SymplecticManifold Ω VF} [hCyl : IsSymplecticCylinder S]
  {c : SymplecticCapacity Ω VF} :
-- imply
  c.cap S = hCyl.capacity_val := by
-- proof
  rw [hCyl.capacity_eq]
  exact c.normalization_cylinder S

/--
[SymplecticCapacity.cap_ball_eq_pi_rsq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticCapacity.lean)
-/
@[path]
private lemma cap_ball_eq_pi_rsq
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {S : SymplecticManifold Ω VF} [hBall : IsSymplecticBall S]
  {c : SymplecticCapacity Ω VF} :
-- imply
  (c.cap S : ℝ) = Real.pi * hBall.radius² := by
-- proof
  rw [c.normalization_ball S]
  rfl

/--
[SymplecticCapacity.cap_cylinder_eq_pi_rsq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticCapacity.lean)
-/
@[path]
private lemma cap_cylinder_eq_pi_rsq
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {S : SymplecticManifold Ω VF} [hCyl : IsSymplecticCylinder S]
  {c : SymplecticCapacity Ω VF} :
-- imply
  (c.cap S : ℝ) = Real.pi * hCyl.radius² := by
-- proof
  rw [c.normalization_cylinder S]
  rfl


-- created on 2026-10-23
-- updated on 2026-12-12
