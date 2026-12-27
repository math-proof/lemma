/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Def.v1.Atlas.Buildings.code.HeckeAlgebra.Generalized
@[expose] public section


namespace GeneralizedHecke

/-- Abstract data of a Hecke algebra associated to a Borel subgroup $B ⊆ G$: an $R$-module
`carrier` with a convolution product making it into an $R$-algebra. -/
structure HeckeAlgebraData (G R : Type*) [Group G] [CommRing R] where
  borel : Subgroup G
  carrier : Type*
  add : carrier → carrier → carrier
  zero : carrier
  smul : R → carrier → carrier
  convolution : carrier → carrier → carrier
  one : carrier
  conv_assoc : ∀ f g h : carrier, convolution (convolution f g) h = convolution f (convolution g h)
  one_conv : ∀ f : carrier, convolution one f = f
  conv_one : ∀ f : carrier, convolution f one = f
  conv_add : ∀ f g h : carrier, convolution f (add g h) = add (convolution f g) (convolution f h)
  add_conv : ∀ f g h : carrier, convolution (add f g) h = add (convolution f h) (convolution g h)
  smul_conv : ∀ (r : R) (f g : carrier), convolution (smul r f) g = smul r (convolution f g)

end GeneralizedHecke
