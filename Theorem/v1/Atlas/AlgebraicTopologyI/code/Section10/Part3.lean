module
public import Mathlib
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section5
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.LocalityPrinciple
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section5.Part6
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part5
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section10.Part5
open CategoryTheory CategoryTheory.Limits AlgebraicTopologyI


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section10.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace Excision

open AlgebraicTopology Set

noncomputable section

/-- For a fixed abelian group `R`, the constant-coefficient `J ↦ ⊕_J R` functor sends
injective functions to monomorphisms. (Split mono when `J` is nonempty; zero object when
empty.) -/
lemma sigmaConst_map_mono_of_injective
    (J K : Type) (f : J → K) (hf : Function.Injective f)
    (R : AddCommGrpCat.{0}) :
    Mono ((sigmaConst.{0} (C := AddCommGrpCat.{0}) |>.obj R).map (↾f)) := by
  by_cases hJ : Nonempty J
  · exact (⟨↾(Function.invFun f), by ext j; exact Function.leftInverse_invFun hf j⟩ :
      SplitMono (↾f)).map (sigmaConst.{0} (C := AddCommGrpCat.{0}) |>.obj R) |>.mono
  · rw [not_nonempty_iff] at hJ
    exact (show IsZero ((sigmaConst.{0} (C := AddCommGrpCat.{0}) |>.obj R).obj J) by
      rw [IsZero.iff_id_eq_zero]
      apply Sigma.hom_ext
      intro j; exact (hJ.false j).elim).mono _

end
end Excision
