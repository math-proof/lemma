module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part5
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
public import Theorem.Category.Atlas.v1.TensorCategories.code.MonoidalFunctorsCohomology
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part5
public import Def.v1.Atlas.TensorCategories.code.Twists.Part4
public import Structure.MonoidalEquiv.Equivalence.Monoidal.Monoidal.IsMonoidal
open scoped TensorProduct


/--
[GaugeEquiv.equivalence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean)
-/
@[path]
private lemma main
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H] :
-- imply
  Equivalence (GaugeEquiv (R := R) (H := H)) :=
-- proof
  ⟨GaugeEquiv.refl, GaugeEquiv.symm, GaugeEquiv.trans⟩

/--
[GaugeEquiv.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean)
-/
@[path]
private lemma refl_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J : (H ⊗[R] H)ˣ} :
-- imply
  GaugeEquiv J J := by
-- proof
  apply GaugeEquiv.refl J

/--
[GaugeEquiv.symm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean)
-/
@[path]
private lemma symm_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J₁ J₂ : (H ⊗[R] H)ˣ}
-- given
  (h : GaugeEquiv J₁ J₂) :
-- imply
  GaugeEquiv J₂ J₁ := by
-- proof
  apply h.symm

/--
[GaugeEquiv.trans](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean)
-/
@[path]
private lemma trans_eq
  {R H : Type u} [CommSemiring R] [Semiring H] [Bialgebra R H]
  {J₁ J₂ J₃ : (H ⊗[R] H)ˣ}
-- given
  (h₁₂ : GaugeEquiv J₁ J₂)
  (h₂₃ : GaugeEquiv J₂ J₃) :
-- imply
  GaugeEquiv J₁ J₃ := by
-- proof
  apply GaugeEquiv.trans h₁₂ h₂₃


-- created on 2026-10-23
-- updated on 2026-12-12
