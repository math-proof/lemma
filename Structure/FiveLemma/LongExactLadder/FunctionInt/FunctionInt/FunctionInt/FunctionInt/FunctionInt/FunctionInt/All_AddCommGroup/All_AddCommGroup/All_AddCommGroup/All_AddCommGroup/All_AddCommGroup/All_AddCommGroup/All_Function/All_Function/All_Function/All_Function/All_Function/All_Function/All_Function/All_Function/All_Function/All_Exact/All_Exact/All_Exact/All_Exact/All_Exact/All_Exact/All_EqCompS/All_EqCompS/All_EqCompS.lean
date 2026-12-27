/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section9.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.HomologySequence
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section9.Part2
public import Structure.FiveLemma.HomologyLadder.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.All_AddCommGroupHA.All_AddCommGroupHB.All_AddCommGroupHC.All_AddCommGroupHA'.All_AddCommGroupHB'.All_AddCommGroupHC'.All_FunctionHA_HB.All_FunctionHB_HC.All_FunctionHCAdd_1HA.All_FunctionHA'_HB'.All_FunctionHB'_HC'.All_FunctionHC'Add_1HA'.All_FunctionHA_HA'.All_FunctionHB_HB'.All_FunctionHC_HC'.All_ExactIMap_PMap.All_ExactPMapAdd_1.All_Exact_IMap.All_ExactIMap'_PMap'.All_ExactPMap'Add_1.All_Exact_IMap'.All_EqCompS.All_EqCompS.All_EqCompS
@[expose] public section
open CategoryTheory


namespace FiveLemma

variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
variable [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup A₄] [AddCommGroup A₅]
variable [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  [AddCommGroup B₄] [AddCommGroup B₅]
/-- A ladder of two long exact sequences (with maps `ι`, `π`, `δ` on each row), connected
by vertical maps `fA`, `fB`, `fC`. This is a streamlined presentation of the data needed
for the 2-out-of-3 isomorphism principle in homology (Corollary 9.5 and Proposition 9.6). -/
structure LongExactLadder where
  A  : ℤ → Type*
  A' : ℤ → Type*
  B  : ℤ → Type*
  B' : ℤ → Type*
  C  : ℤ → Type*
  C' : ℤ → Type*
  [grpA  : ∀ n, AddCommGroup (A n)]
  [grpA' : ∀ n, AddCommGroup (A' n)]
  [grpB  : ∀ n, AddCommGroup (B n)]
  [grpB' : ∀ n, AddCommGroup (B' n)]
  [grpC  : ∀ n, AddCommGroup (C n)]
  [grpC' : ∀ n, AddCommGroup (C' n)]
  ι  : ∀ n, A n →+ B n
  π  : ∀ n, B n →+ C n
  δ  : ∀ n, C (n + 1) →+ A n
  ι' : ∀ n, A' n →+ B' n
  π' : ∀ n, B' n →+ C' n
  δ' : ∀ n, C' (n + 1) →+ A' n
  fA : ∀ n, A n →+ A' n
  fB : ∀ n, B n →+ B' n
  fC : ∀ n, C n →+ C' n
  exact_δι : ∀ n, Function.Exact (δ n) (ι n)
  exact_ιπ : ∀ n, Function.Exact (ι n) (π n)
  exact_πδ : ∀ n, Function.Exact (π (n + 1)) (δ n)
  exact_δ'ι' : ∀ n, Function.Exact (δ' n) (ι' n)
  exact_ι'π' : ∀ n, Function.Exact (ι' n) (π' n)
  exact_π'δ' : ∀ n, Function.Exact (π' (n + 1)) (δ' n)
  comm_ι : ∀ n, (ι' n).comp (fA n) = (fB n).comp (ι n)
  comm_π : ∀ n, (π' n).comp (fB n) = (fC n).comp (π n)
  comm_δ : ∀ n, (δ' n).comp (fC (n + 1)) = (fA n).comp (δ n)

end FiveLemma
