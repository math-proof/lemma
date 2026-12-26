module
public import Instance.MonoidalCategoryStruct.CG
@[expose] public section
open CategoryTheory


namespace CG

section

variable {G : Type u} [Monoid G] {A : Type v} [CommGroup A]
variable {ω : NormalizedGroupCocycle3 G A}

/-- `CG G A ω` is a monoidal category: the pentagon axiom follows from
the cocycle identity of `ω` and the triangle axiom from normalisation.
This is the construction of `Vec_G^ω` (EGNO §1.7). -/
instance monoidalCategory : MonoidalCategory (CG G A ω) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Hom.ext (show (1 : A) * 1 = 1 from by simp))
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => Hom.ext (by
      show f₁.val * f₂.val * (g₁.val * g₂.val) = (f₁.val * g₁.val) * (f₂.val * g₂.val)
      simp [mul_comm, mul_left_comm]))
    (associator_naturality := fun f₁ f₂ f₃ => Hom.ext (by
      show (f₁.val * f₂.val) * f₃.val * ω.toFun _ _ _ =
           ω.toFun _ _ _ * (f₁.val * (f₂.val * f₃.val))
      rw [f₁.eq, f₂.eq, f₃.eq]; simp [mul_comm, mul_left_comm]))
    (leftUnitor_naturality := fun f => Hom.ext (by
      show 1 * f.val * 1 = 1 * f.val; simp))
    (rightUnitor_naturality := fun f => Hom.ext (by
      show f.val * 1 * 1 = 1 * f.val; simp))
    (pentagon := fun W X Y Z => Hom.ext (by
      show ω.toFun W.val X.val Y.val * 1 *
           (ω.toFun W.val (X.val * Y.val) Z.val *
           (1 * ω.toFun X.val Y.val Z.val)) =
           ω.toFun (W.val * X.val) Y.val Z.val *
           ω.toFun W.val X.val (Y.val * Z.val)
      simp only [mul_one, one_mul]
      have h := (ω.cocycle_cond W.val X.val Y.val Z.val).symm
      rw [mul_assoc] at h; exact h))
    (triangle := fun X Y => Hom.ext (by
      show ω.toFun X.val 1 Y.val * (1 * 1) = 1 * 1; simp [ω.normalized]))

end

end CG
