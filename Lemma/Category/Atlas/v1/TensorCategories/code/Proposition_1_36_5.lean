import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.TensorCategories.code.Proposition_1_36_5
open TensorCategories


/--
[cocycleH2ToFiberFunctorClass_mk](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean)
-/
@[path]
private lemma cocycleH2ToFiberFunctorClass_mk
  {k G : Type u} [Field k] [Group G]
  {J : Cocycle2 G kˣ} :
-- imply
  cocycleH2ToFiberFunctorClass k G (Quotient.mk (cocycleCohomologousSetoid G kˣ) J) = Quotient.mk (monoidalFiberFunctorSetoid k (VecG k G)) (cocycleToFiberFunctor k G J) :=
-- proof
  rfl

/--
[cocycleH2ToFiberFunctorClass_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean)
-/
@[path]
private lemma cocycleH2ToFiberFunctorClass_injective
  {k G : Type u} [Field k] [Group G] :
-- imply
  Function.Injective (cocycleH2ToFiberFunctorClass k G) := by
-- proof
  intro q₁ q₂ h
  obtain ⟨J₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨J₂, rfl⟩ := Quotient.exists_rep q₂
  apply Quotient.sound
  rw [cocycleH2ToFiberFunctorClass_mk, cocycleH2ToFiberFunctorClass_mk] at h
  exact (cocycleToFiberFunctor_iso_iff_cohomologous k G J₁ J₂).mp (Quotient.exact h)

/--
[cocycleH2ToFiberFunctorClass_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean)
-/
@[path]
private lemma cocycleH2ToFiberFunctorClass_surjective
  {k G : Type u} [Field k] [Group G] :
-- imply
  Function.Surjective (cocycleH2ToFiberFunctorClass k G) := by
-- proof
  intro q
  obtain ⟨FF, rfl⟩ := Quotient.exists_rep q
  obtain ⟨J, hJ⟩ := cocycleToFiberFunctor_surj k G FF
  refine ⟨Quotient.mk (cocycleCohomologousSetoid G kˣ) J, ?_⟩
  rw [cocycleH2ToFiberFunctorClass_mk]
  exact Quotient.sound ((monoidalFiberFunctorSetoid k (VecG k G)).iseqv.symm hJ)

/--
[cocycleH2ToFiberFunctorClass_bijective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean)
-/
@[path]
private lemma cocycleH2ToFiberFunctorClass_bijective
  {k G : Type u} [Field k] [Group G] :
-- imply
  Function.Bijective (cocycleH2ToFiberFunctorClass k G) :=
-- proof
  ⟨cocycleH2ToFiberFunctorClass_injective, cocycleH2ToFiberFunctorClass_surjective⟩

/--
[Proposition_1_36_5](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean)
-/
@[path]
private lemma main
  {k G : Type u} [Field k] [Group G] :
-- imply
  Nonempty (MonoidalFiberFunctorIsoClasses k (VecG k G) ≃ CocycleH2 G kˣ) :=
-- proof
  ⟨(Equiv.ofBijective (cocycleH2ToFiberFunctorClass k G) cocycleH2ToFiberFunctorClass_bijective).symm⟩


-- created on 2026-10-23
-- updated on 2027-01-02
