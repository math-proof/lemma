/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Def.v1.Atlas.Buildings.code.HeckeAlgebra.Generic
public import Structure.HeckeAlgebra.GenericAlgebra.Type.FunctionGroup_Carrier.Function_FunctionCarrierS.FunctionCarrierFunctionCarrierS.FunctionCarrierFunctionCarrierS.StructureConstants.Let.Let.All_EqMulBasis1.All_EqMul_Basis1.All_Eq_AddMulS.All_Eq_AddMulS.All_Eq_Smul_Mul.All_Eq_Smul_Mul.Let.Let.All_Imp_ImpAll_Function_Function
public import Structure.HeckeAlgebra.IwahoriHeckeData.Function

@[expose] public section

namespace HeckeAlgebra

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

variable {R : Type*} [CommRing R]

section CoxeterLemmas

variable {M : CoxeterMatrix B}

/-- Converts Iwahori–Hecke parameters $q_s$ into the generic structure constants
$(a_s, b_s) = (q_s - 1, q_s)$. -/
def IwahoriHeckeData.toStructureConstants (d : IwahoriHeckeData B R) :
    StructureConstants B R where
  a s := d.q s - 1
  b s := d.q s

end CoxeterLemmas
end HeckeAlgebra
