module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec20GrassmannianCotangent
public import Abbrev.Type.Grassmannian.Nat.Type.Type
open Module
public section


/--
[prop37_cotangent_dim_explicit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20GrassmannianCotangent.lean)
-/
theorem prop37_cotangent_dim_explicit
  {F : Type u}
  [Field F]
  {W : Type v}
  [AddCommGroup W]
  [Module F W]
  [FiniteDimensional F W]
  {kk : ℕ}
  {V : Module.Grassmannian F W kk} :
-- imply
  Module.finrank F (grassmannianCotangentSpace F W kk V) = kk * (Module.finrank F W - kk) := by
-- proof
  rw [prop37_grassmannian_cotangent_dim, grassmannian_quotient_finrank, grassmannian_submodule_finrank]

/--
[prop37_tangent_dim_explicit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20GrassmannianCotangent.lean)
-/
theorem prop37_tangent_dim_explicit
  {F : Type u}
  [Field F]
  {W : Type v}
  [AddCommGroup W]
  [Module F W]
  [FiniteDimensional F W]
  {kk : ℕ}
  {V : Module.Grassmannian F W kk} :
-- imply
  Module.finrank F (grassmannianTangentSpace F W kk V) = (Module.finrank F W - kk) * kk := by
-- proof
  rw [prop37_grassmannian_tangent_dim, grassmannian_quotient_finrank, grassmannian_submodule_finrank]

/--
[prop37_tangent_cotangent_dim_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20GrassmannianCotangent.lean)
-/
theorem prop37_tangent_cotangent_dim_eq
  {F : Type u}
  [Field F]
  {W : Type v}
  [AddCommGroup W]
  [Module F W]
  [FiniteDimensional F W]
  {kk : ℕ}
  {V : Module.Grassmannian F W kk} :
-- imply
  Module.finrank F (grassmannianTangentSpace F W kk V) = Module.finrank F (grassmannianCotangentSpace F W kk V) := by
-- proof
  rw [prop37_tangent_dim_explicit, prop37_cotangent_dim_explicit]
  ring

/--
[prop37_grassmannian_dimension](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20GrassmannianCotangent.lean)
-/
theorem prop37_grassmannian_dimension
  {F : Type u}
  [Field F]
  {W : Type v}
  [AddCommGroup W]
  [Module F W]
  {n kk : ℕ}
  [FiniteDimensional F W]
  {V : Module.Grassmannian F W kk}
-- given
  (hW : Module.finrank F W = n) :
-- imply
  Module.finrank F (grassmannianCotangentSpace F W kk V) = kk * (n - kk) := by
-- proof
  rw [prop37_cotangent_dim_explicit, hW]

/--
[prop37_projective_cotangent_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec20GrassmannianCotangent.lean)
-/
theorem prop37_projective_cotangent_dim
  {F : Type u}
  [Field F]
  {W : Type v}
  [AddCommGroup W]
  [Module F W]
  {n : ℕ}
  [FiniteDimensional F W]
  {V : Module.Grassmannian F W 1}
-- given
  (hW : Module.finrank F W = n + 1) :
-- imply
  Module.finrank F (grassmannianCotangentSpace F W 1 V) = n := by
-- proof
  rw [prop37_cotangent_dim_explicit, hW]
  simp


-- created on 2026-10-23
