module
public import Mathlib.RingTheory.Support
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Def.v1.Atlas.LieGroups.code.DModuleApplications.Part4
public import Structure.HCClassifyingDatum.𝓕.Set𝓕.EqOrbitS.SubgroupK.Eq_StabilizerK_Basepoint.Type.AddCommGroup.ModuleComplex.RepresentationComplex.IsIrreducible.LieSubalgebraComplex𝔤.Function𝔤_Complex.FunctionLieKxFunction.All_Eq_SMulChar_lieKx
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Class.DModulesII.IsDaffine.Type.Category.Type
public import Structure.DModulesII.IsAffineAlgebraicGroup.FG
@[expose] public section
open CategoryTheory


namespace DModulesII

universe u_dxmod u_aag
variable (k : Type u_aag) [Field k]
         (K : Type u_aag) [Group K]
         (𝔨 : Type u_aag) [LieRing 𝔨] [LieAlgebra k 𝔨]
         (D : Type u_aag) [Ring D] [Algebra k D]
class IsAntidominant {k' : Type*} [Field k'] (𝔥star : Type*)
    (posRoots : Set 𝔥star) (pairing : 𝔥star → 𝔥star → k') (lam : 𝔥star) : Prop where
  not_pos_int_pairing : ∀ α ∈ posRoots, ¬(∃ n : ℕ, n > 0 ∧ pairing lam α = (n : k'))

end DModulesII
