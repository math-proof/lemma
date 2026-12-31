-- Carved from Lemma/Definitions/Def_ModularForm_KatzLevelOne.lean: instance decls only.

module

public import Mathlib
public import Structure.ModularForm_KatzLevelOne

@[expose] public section

universe u

noncomputable section

open WeierstrassCurve


namespace KatzModularForm

variable {R : Type u} [CommRing R] {k l : ℤ}


instance : Zero (KatzModularForm R k) :=
  ⟨{ toFun := fun _ _ _ _ _ => 0
     map_toFun := by intros; simp
     toFun_variableChange := by intros; simp }⟩

instance : Add (KatzModularForm R k) :=
  ⟨fun F G =>
    { toFun := fun _ _ _ W hW => F.toFun W hW + G.toFun W hW
      map_toFun := by
        intro A B _ _ _ _ f W hW hW'
        rw [map_add, F.map_toFun f W hW hW', G.map_toFun f W hW hW']
      toFun_variableChange := by
        intro A _ _ C W hW hW'
        rw [F.toFun_variableChange C W hW hW', G.toFun_variableChange C W hW hW', mul_add] }⟩

instance : Neg (KatzModularForm R k) :=
  ⟨fun F =>
    { toFun := fun _ _ _ W hW => -F.toFun W hW
      map_toFun := by
        intro A B _ _ _ _ f W hW hW'
        rw [map_neg, F.map_toFun f W hW hW']
      toFun_variableChange := by
        intro A _ _ C W hW hW'
        rw [F.toFun_variableChange C W hW hW', mul_neg] }⟩

instance : Sub (KatzModularForm R k) :=
  ⟨fun F G =>
    { toFun := fun _ _ _ W hW => F.toFun W hW - G.toFun W hW
      map_toFun := by
        intro A B _ _ _ _ f W hW hW'
        rw [map_sub, F.map_toFun f W hW hW', G.map_toFun f W hW hW']
      toFun_variableChange := by
        intro A _ _ C W hW hW'
        rw [F.toFun_variableChange C W hW hW', G.toFun_variableChange C W hW hW', mul_sub] }⟩

instance : SMul R (KatzModularForm R k) :=
  ⟨fun c F =>
    { toFun := fun _ _ _ W hW => c • F.toFun W hW
      map_toFun := by
        intro A B _ _ _ _ f W hW hW'
        rw [map_smul, F.map_toFun f W hW hW']
      toFun_variableChange := by
        intro A _ _ C W hW hW'
        rw [F.toFun_variableChange C W hW hW', mul_smul_comm] }⟩


attribute [local ext] KatzModularForm

instance : AddCommGroup (KatzModularForm R k) where
  add_assoc F G H := by ext; exact add_assoc _ _ _
  zero_add F := by ext; exact zero_add _
  add_zero F := by ext; exact add_zero _
  add_comm F G := by ext; exact add_comm _ _
  neg_add_cancel F := by ext; exact neg_add_cancel _
  sub_eq_add_neg F G := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module R (KatzModularForm R k) where
  one_smul F := by ext; exact one_smul R _
  mul_smul a b F := by ext; exact mul_smul _ _ _
  smul_zero a := by ext; exact smul_zero _
  smul_add a F G := by ext; exact smul_add _ _ _
  add_smul a b F := by ext; exact add_smul _ _ _
  zero_smul F := by ext; exact zero_smul R _


end KatzModularForm

end
