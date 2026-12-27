module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part4
@[expose] public section
open DifferentialFormSpace


/-- **Symplectic sum (existence).**

Given two symplectic manifolds $(M_1, \omega_1)$, $(M_2, \omega_2)$ and a common
codimension-2 symplectic submanifold $Q$ with inclusions pulling back the ambient
symplectic forms to $\omega_Q$, there exists a new symplectic manifold $R$ with
embeddings $j_k : M_k \hookrightarrow R$ such that $j_k^*\omega_R = \omega_k$.
Moreover $R$ admits a closed 2-form $\eta$ that is exact on each $M_k$ but not on
$R$, witnessing a new cohomology class created by the sum. -/
class IsFinitelyPresented (G : Type*) [Group G] : Prop where
  has_finite_presentation : ∃ (n m : ℕ) (f : FreeGroup (Fin n) →* G),
    Function.Surjective f ∧
    ∃ (rels : Fin m → FreeGroup (Fin n)),
      MonoidHom.ker f = Subgroup.normalClosure (Set.range rels)
