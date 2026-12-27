/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/SL2CRepresentations.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Theorem.v1.Atlas.LieGroups.code.SL2Basics.Part4
public import Lemma.Nat.basisHC.eq.SMul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Def.v1.Atlas.LieGroups.code.SL2CRepresentations
public import Structure.PSActionBundle.FunctionIntFunctionRealFunctionSL2CSimeqLpSFun_Complex2.All_EqActionS
public import Structure.CSActionBundle.Function_FunctionLtNeg1_Function_FunctionSL2CSimeqLpSFun_Complex2.All_EqActionS
@[expose] public section
open Complex
open scoped Classical


structure HCBimoduleParam where
  mu : ℂ
  lam : ℂ
  diff_is_int : ∃ n : ℤ, lam - mu = (n : ℂ)
