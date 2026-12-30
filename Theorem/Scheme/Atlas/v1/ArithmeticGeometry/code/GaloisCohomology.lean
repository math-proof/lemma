module
import all Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part4
import all Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part5
import all Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part6

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.SeparableClosure
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part9
public import Abbrev.Type.WeierstrassCurve.Type

public section

namespace GaloisCohomology
namespace CrossedHom

variable {G A : Type*} [Mul G] [AddCommGroup A] [SMul G A]

/-- The coercion of a constructed `CrossedHom.mk f hf` to a function is `f` itself. -/
@[simp]
theorem coe_mk (f : G → A) (hf) : (CrossedHom.mk f hf : G → A) = f := rfl

/-- The cocycle condition rewritten in the convenient form
$\alpha(\tau\sigma) = \alpha(\tau) + \tau \cdot \alpha(\sigma)$. -/
theorem cocycle_condition_eq (α : CrossedHom G A) (τ σ : G) :
    α (τ * σ) = α τ + τ • α σ := by
  have := α.cocycle_condition τ σ
  rwa [add_comm] at this

/-- A bundled crossed hom is a crossed hom (as a predicate on its underlying function). -/
theorem isCrossedHom (α : CrossedHom G A) : IsCrossedHom (α : G → A) :=
  α.cocycle_condition


end CrossedHom
namespace ContCrossedHom

variable {G A : Type*} [Mul G] [AddCommGroup A] [SMul G A]
    [TopologicalSpace G] [TopologicalSpace A]

/-- Coercion of a constructed `ContCrossedHom.mk f hf` returns `f`. -/
@[simp]
theorem coe_mk' (f : CrossedHom G A) (hf) : (ContCrossedHom.mk f hf : G → A) = f := rfl

/-- Restated cocycle identity for continuous crossed homs:
$\alpha(\tau\sigma) = \alpha(\tau) + \tau \cdot \alpha(\sigma)$. -/
theorem cocycle_condition_eq (α : ContCrossedHom G A) (τ σ : G) :
    α (τ * σ) = α τ + τ • α σ :=
  α.toCrossedHom.cocycle_condition_eq τ σ

/-- The underlying function of a continuous crossed hom is continuous. -/
theorem continuous (α : ContCrossedHom G A) : Continuous α :=
  α.continuous_toFun

/-- Underlying crossed-hom property of a continuous crossed hom. -/
theorem isCrossedHom (α : ContCrossedHom G A) : IsCrossedHom (α : G → A) :=
  α.toCrossedHom.cocycle_condition

/-- Restatement of the cocycle condition in Mathlib's `IsCocycle₁` form. -/
theorem isCocycle₁ (α : ContCrossedHom G A) : groupCohomology.IsCocycle₁ (α : G → A) :=
  α.toCrossedHom.cocycle_condition

end ContCrossedHom

section PrincipalCrossedHom

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Unfolding: $\alpha$ is a coboundary iff there exists $P \in A$ with
$\sigma \cdot P - P = \alpha(\sigma)$ for all $\sigma$. -/
theorem isPrincipalCrossedHom_iff (α : G → A) :
    IsPrincipalCrossedHom α ↔ ∃ P : A, ∀ σ : G, σ • P - P = α σ :=
  Iff.rfl

theorem principalCrossedHom_apply (P : A) (σ : G) :
    principalCrossedHom P σ = σ • P - P := by unfold principalCrossedHom; rfl

theorem mem_principalCrossedHomSubgroup_iff (α : CrossedHom G A) :
    α ∈ principalCrossedHomSubgroup G A ↔ IsPrincipalCrossedHom (α : G → A) :=
  Iff.rfl

section Continuous

variable [TopologicalSpace G] [TopologicalSpace A]
    [ContinuousAdd A] [ContinuousNeg A] [ContinuousSMul G A]

theorem contPrincipalCrossedHom_apply (P : A) (σ : G) :
    contPrincipalCrossedHom P σ = σ • P - P := by unfold contPrincipalCrossedHom; rfl

theorem mem_contPrincipalCrossedHomSubgroup_iff (α : ContCrossedHom G A) :
    α ∈ contPrincipalCrossedHomSubgroup G A ↔ IsPrincipalCrossedHom (α : G → A) :=
  Iff.rfl

end Continuous

end PrincipalCrossedHom

section H1

variable (G A : Type*) [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]
    [ContinuousSMul G A]

/-- Equality criterion in $H^1$: $[\alpha] = [\beta]$ iff $\alpha - \beta$ is a principal crossed
homomorphism. -/
theorem H1.eq_iff (α β : ContCrossedHom G A) :
    H1.mk G A α = H1.mk G A β ↔ α - β ∈ contPrincipalCrossedHomSubgroup G A := by
  rw [H1.mk, H1.mk, QuotientAddGroup.eq]
  constructor
  · intro h
    have : -(-α + β) = α - β := by abel
    rw [← this]
    exact (contPrincipalCrossedHomSubgroup G A).neg_mem h
  · intro h
    have : -α + β = -(α - β) := by abel
    rw [this]
    exact (contPrincipalCrossedHomSubgroup G A).neg_mem h

end H1
end GaloisCohomology
