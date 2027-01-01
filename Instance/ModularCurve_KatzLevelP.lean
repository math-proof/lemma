-- Carved from Lemma/Definitions/Def_ModularCurve_KatzLevelP.lean: instance decls only.

module

public import Mathlib
public import Instance.ModularForm_KatzLevelOne
public import Structure.ModularCurve_KatzLevelP

@[expose] public section

set_option autoImplicit false

universe u v w

noncomputable section

open WeierstrassCurve Polynomial

namespace ModularCurve


namespace KatzLevelPForm

variable {R : Type u} [CommRing R] {p : ℕ} {k l : ℤ}

instance : Zero (KatzLevelPForm R p k) :=
  ⟨{ toFun := fun _ _ _ _ _ _ _ => 0
     map_toFun := by intros; simp
     toFun_variableChange := by intros; simp }⟩

instance : Add (KatzLevelPForm R p k) :=
  ⟨fun F G =>
    { toFun := fun _ _ _ W hW D hD => F.toFun W hW D hD + G.toFun W hW D hD
      map_toFun := by
        intro A B _ _ _ _ f W hW hW' D hD hD'
        rw [map_add, F.map_toFun f W hW hW' D hD hD', G.map_toFun f W hW hW' D hD hD']
      toFun_variableChange := by
        intro A _ _ C W hW hW' D hD hD'
        rw [F.toFun_variableChange C W hW hW' D hD hD',
          G.toFun_variableChange C W hW hW' D hD hD', mul_add] }⟩

instance : Neg (KatzLevelPForm R p k) :=
  ⟨fun F =>
    { toFun := fun _ _ _ W hW D hD => -F.toFun W hW D hD
      map_toFun := by
        intro A B _ _ _ _ f W hW hW' D hD hD'
        rw [map_neg, F.map_toFun f W hW hW' D hD hD']
      toFun_variableChange := by
        intro A _ _ C W hW hW' D hD hD'
        rw [F.toFun_variableChange C W hW hW' D hD hD', mul_neg] }⟩

instance : Sub (KatzLevelPForm R p k) :=
  ⟨fun F G =>
    { toFun := fun _ _ _ W hW D hD => F.toFun W hW D hD - G.toFun W hW D hD
      map_toFun := by
        intro A B _ _ _ _ f W hW hW' D hD hD'
        rw [map_sub, F.map_toFun f W hW hW' D hD hD', G.map_toFun f W hW hW' D hD hD']
      toFun_variableChange := by
        intro A _ _ C W hW hW' D hD hD'
        rw [F.toFun_variableChange C W hW hW' D hD hD',
          G.toFun_variableChange C W hW hW' D hD hD', mul_sub] }⟩

instance : SMul R (KatzLevelPForm R p k) :=
  ⟨fun c F =>
    { toFun := fun _ _ _ W hW D hD => c • F.toFun W hW D hD
      map_toFun := by
        intro A B _ _ _ _ f W hW hW' D hD hD'
        rw [map_smul, F.map_toFun f W hW hW' D hD hD']
      toFun_variableChange := by
        intro A _ _ C W hW hW' D hD hD'
        rw [F.toFun_variableChange C W hW hW' D hD hD', mul_smul_comm] }⟩


instance : AddCommGroup (KatzLevelPForm R p k) := by
  have inj : Function.Injective (toFun : KatzLevelPForm R p k → _) := by
    rintro ⟨F, _, _⟩ ⟨G, _, _⟩ h
    congr
  exact {
    add_assoc F G H := inj (by funext; exact add_assoc _ _ _)
    zero_add F := inj (by funext; exact zero_add _)
    add_zero F := inj (by funext; exact add_zero _)
    add_comm F G := inj (by funext; exact add_comm _ _)
    neg_add_cancel F := inj (by funext; exact neg_add_cancel _)
    sub_eq_add_neg F G := inj (by funext; exact sub_eq_add_neg _ _)
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

instance : Module R (KatzLevelPForm R p k) := by
  have inj : Function.Injective (toFun : KatzLevelPForm R p k → _) := by
    rintro ⟨F, _, _⟩ ⟨G, _, _⟩ h
    congr
  exact {
    one_smul F := inj (by funext; exact one_smul R _)
    mul_smul a b F := inj (by funext; exact mul_smul _ _ _)
    smul_zero a := inj (by funext; exact smul_zero _)
    smul_add a F G := inj (by funext; exact smul_add _ _ _)
    add_smul a b F := inj (by funext; exact add_smul _ _ _)
    zero_smul F := inj (by funext; exact zero_smul R _)
  }

end KatzLevelPForm

namespace KatzGamma0Form

variable {R : Type u} [CommRing R] {p : ℕ} {k l : ℤ}

instance : Zero (KatzGamma0Form R p k) := ⟨⟨0, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩

instance : Add (KatzGamma0Form R p k) :=
  ⟨fun F G => ⟨F.toKatzLevelPForm + G.toKatzLevelPForm,
    fun _ _ _ W hW D E hD hE h =>
      congrArg₂ (· + ·) (F.dependsOnlyOnSndLine W hW D E hD hE h) (G.dependsOnlyOnSndLine W hW D E hD hE h)⟩⟩

instance : Neg (KatzGamma0Form R p k) :=
  ⟨fun F => ⟨-F.toKatzLevelPForm,
    fun _ _ _ W hW D E hD hE h => congrArg Neg.neg (F.dependsOnlyOnSndLine W hW D E hD hE h)⟩⟩

instance : Sub (KatzGamma0Form R p k) :=
  ⟨fun F G => ⟨F.toKatzLevelPForm - G.toKatzLevelPForm,
    fun _ _ _ W hW D E hD hE h =>
      congrArg₂ (· - ·) (F.dependsOnlyOnSndLine W hW D E hD hE h) (G.dependsOnlyOnSndLine W hW D E hD hE h)⟩⟩

instance : SMul R (KatzGamma0Form R p k) :=
  ⟨fun c F => ⟨c • F.toKatzLevelPForm,
    fun _ _ _ W hW D E hD hE h => congrArg (c • ·) (F.dependsOnlyOnSndLine W hW D E hD hE h)⟩⟩

instance : AddCommGroup (KatzGamma0Form R p k) := by
  have inj : Function.Injective (toKatzLevelPForm : KatzGamma0Form R p k → _) := by
    rintro ⟨F, _⟩ ⟨G, _⟩ h
    congr
  exact {
    add_assoc F G H := inj (add_assoc _ _ _)
    zero_add F := inj (zero_add _)
    add_zero F := inj (add_zero _)
    add_comm F G := inj (add_comm _ _)
    neg_add_cancel F := inj (neg_add_cancel _)
    sub_eq_add_neg F G := inj (sub_eq_add_neg _ _)
    nsmul := nsmulRec
    zsmul := zsmulRec
  }

instance : Module R (KatzGamma0Form R p k) := by
  have inj : Function.Injective (toKatzLevelPForm : KatzGamma0Form R p k → _) := by
    rintro ⟨F, _⟩ ⟨G, _⟩ h
    congr
  exact {
    one_smul F := inj (one_smul R _)
    mul_smul a b F := inj (mul_smul _ _ _)
    smul_zero a := inj (smul_zero _)
    smul_add a F G := inj (smul_add _ _ _)
    add_smul a b F := inj (add_smul _ _ _)
    zero_smul F := inj (zero_smul R _)
  }

end KatzGamma0Form

end ModularCurve


end
