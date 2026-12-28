/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HamiltonianVectorFields.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Theorem.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields
public import Class.HasLieBracket.FunctionNat.Type.DifferentialFormSpace
public import Structure.SymplecticIsotopy.FunctionRealDFSMorphism_VF.FunctionRealVF.All_IsSymplecticVectorField.All_EqPullback.All_EqPullback_Ω
public import Structure.TimeDependentHamiltonianFlow.FunctionReal.Function_HamiltonianVectorField.FunctionRealDFSMorphism_VF.All_EqPullback.All_Function.All_Eq_Pullback_LInstXHv_t.All_ImpAllS_Eq

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- A time-dependent Hamiltonian flow is automatically a symplectic isotopy, with generating
vector field $X_t := X_{H_t}$. -/
def SymplecticIsotopy.ofHamiltonian
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    {S : SymplecticManifold Ω VF}
    (flow : TimeDependentHamiltonianFlow S) :
    SymplecticIsotopy S where
  φ_t := flow.φ_t
  X_t := fun t => (flow.hv_t t).X
  symplectic := fun t => by
    change inst.L (flow.hv_t t).X S.ω = (0 : Ω 2)
    rw [cartan_formula (flow.hv_t t).X S.ω]
    rw [(flow.hv_t t).defining_eq, inst.d_squared, S.closed, ι_zero_val, add_zero]
  φ_zero := flow.φ_zero
  preserves_ω := by
    intro t
    apply flow.deriv_zero_const S.ω
    intro s
    rw [flow.flow_ode s S.ω]
    have hL : inst.L (flow.hv_t s).X S.ω = (0 : Ω 2) := by
      rw [cartan_formula (flow.hv_t s).X S.ω]
      rw [(flow.hv_t s).defining_eq, inst.d_squared, S.closed, ι_zero_val, add_zero]
    rw [hL]
    simpa using (flow.φ_t s).pullback_smul (0 : ℝ) (0 : Ω 2)


