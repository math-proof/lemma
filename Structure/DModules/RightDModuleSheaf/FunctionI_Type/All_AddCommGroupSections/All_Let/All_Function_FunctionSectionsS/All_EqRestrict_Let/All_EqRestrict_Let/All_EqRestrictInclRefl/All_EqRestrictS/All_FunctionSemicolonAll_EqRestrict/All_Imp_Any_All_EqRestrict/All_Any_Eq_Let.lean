/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModules.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Derivation.Lie
public import Def.v1.Atlas.LieGroups.code.DModules.Part2
public import Structure.DModules.LeftDModuleSheaf.FunctionI_Type.All_AddCommGroupSections.All_Module_Sections_ToSemiring_ToAddCommMonoidInstAddCommGroup.All_Function_FunctionSectionsS.All_EqRestrict_Let.All_EqRestrict_Let.All_EqRestrictInclRefl.All_EqRestrictS.All_FunctionSemicolonAll_EqRestrict.All_Imp_Any_All_EqRestrict.All_Any_Eq_Let.All_Let
@[expose] public section


namespace DModules

universe u v w
open scoped TensorProduct
variable {k : Type u} [CommRing k]
structure RightDModuleSheaf (k : Type u) [CommRing k] (D : SheafOfDiffOps.{u, v, w} k) where
  sections : D.I → Type w
  instAddCommGroup : ∀ i, AddCommGroup (sections i)
  instModule : ∀ i, letI := D.instDiffRing i
    @Module (D.diffOpsRing i)ᵐᵒᵖ (sections i) (inferInstance : Semiring _)
      (instAddCommGroup i).toAddCommMonoid
  restrict : ∀ {i j}, D.incl i j → sections i → sections j
  restrict_add : ∀ {i j} (h : D.incl i j) (s t : sections i),
    restrict h (letI := instAddCommGroup i; s + t) =
    letI := instAddCommGroup j; restrict h s + restrict h t
  restrict_smul : ∀ {i j} (h : D.incl i j) (d : (D.diffOpsRing i)ᵐᵒᵖ) (s : sections i),
    restrict h (letI := D.instDiffRing i; letI := instModule i; d • s) =
    letI := D.instDiffRing j; letI := instModule j;
    MulOpposite.op (D.diffOpsRestrict h (MulOpposite.unop d)) • restrict h s
  restrict_id : ∀ (i : D.I) (s : sections i), restrict (D.incl_refl i) s = s
  restrict_comp : ∀ {i j k : D.I} (hij : D.incl i j) (hjk : D.incl j k) (s : sections i),
    restrict (D.incl_trans hij hjk) s = restrict hjk (restrict hij s)
  locality : ∀ (i : D.I) (s : sections i),
    (∀ j, ∀ h : D.incl i j, restrict h s = letI := instAddCommGroup j; 0) →
    s = letI := instAddCommGroup i; 0
  gluing : ∀ {i : D.I} (cover : D.I → Prop)
    (hcover : ∀ j, cover j → D.incl i j)
    (sec : ∀ j, cover j → sections j),
    (∀ (j : D.I) (hj : cover j) (l : D.I) (hl : cover l)
      (m : D.I) (hjm : D.incl j m) (hlm : D.incl l m),
      restrict hjm (sec j hj) = restrict hlm (sec l hl)) →
    ∃ s : sections i, ∀ j (hj : cover j), restrict (hcover j hj) s = sec j hj
  quasicoherent : ∀ {i j} (h : D.incl i j) (s : sections j),
    ∃ (n : ℕ) (fs : Fin n → D.coordRing j) (gs : Fin n → sections i),
    s = letI := instAddCommGroup j
        letI := D.instDiffRing j
        letI := instModule j
        letI := D.instCommRing j
        letI := D.instDiffAlgebra j
        Finset.sum Finset.univ fun t =>
          MulOpposite.op (algebraMap (D.coordRing j) (D.diffOpsRing j) (fs t)) • restrict h (gs t)

end DModules
