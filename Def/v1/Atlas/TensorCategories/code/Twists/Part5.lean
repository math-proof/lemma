module

public import Mathlib

public section

/- https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/TensorCategories/code/Twists.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

open CategoryTheory

/-- Opaque placeholder for the monoidal category `Vec_G` of `G`-graded vector spaces. -/
opaque VecG.{u} (k : Type u) [Field k] (G : Type u) [Group G] : Type u := PUnit
