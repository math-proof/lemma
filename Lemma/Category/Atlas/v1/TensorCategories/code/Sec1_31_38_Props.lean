import Mathlib
import Initialize.Tactic.Attr.Basic
import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
open CategoryTheory Category
open scoped TensorProduct


/--
[prop_1_34_4](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Sec1_31_38_Props.lean)
-/
lemma TensorCategories.prop_1_34_4
  {R : Type u} [CommSemiring R]
  {H : Type v} [Semiring H] [Algebra R H] [hQB : QuasiBialgebra R H] :
-- imply
  (∀ a : H, QuasiBialgebra.idTensorComul R H hQB.comul a * (hQB.Φ : H ⊗[R] (H ⊗[R] H)) = (hQB.Φ : H ⊗[R] (H ⊗[R] H)) * QuasiBialgebra.comulTensorId R H hQB.comul a) ∧ ((1 : H) ⊗ₜ[R] (hQB.Φ : H ⊗[R] (H ⊗[R] H)) * QuasiBialgebra.idComulId R H hQB.comul (hQB.Φ : H ⊗[R] (H ⊗[R] H)) * QuasiBialgebra.embedPhiRight R H (hQB.Φ : H ⊗[R] (H ⊗[R] H)) = QuasiBialgebra.idIdComul R H hQB.comul (hQB.Φ : H ⊗[R] (H ⊗[R] H)) * QuasiBialgebra.comulIdId R H hQB.comul (hQB.Φ : H ⊗[R] (H ⊗[R] H))) ∧ ((Algebra.TensorProduct.lid R H).toAlgHom.comp ((Algebra.TensorProduct.map hQB.counit (AlgHom.id R H)).comp hQB.comul) = AlgHom.id R H) ∧ ((Algebra.TensorProduct.rid R R H).toAlgHom.comp ((Algebra.TensorProduct.map (AlgHom.id R H) hQB.counit).comp hQB.comul) = AlgHom.id R H) ∧ (QuasiBialgebra.idCounitId R H hQB.counit (hQB.Φ : H ⊗[R] (H ⊗[R] H)) = 1) :=
-- proof
  ⟨hQB.quasi_coassoc, hQB.pentagon, hQB.left_counit, hQB.right_counit, hQB.Φ_counit⟩

/--
[prop_1_35_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Sec1_31_38_Props.lean)
-/
lemma TensorCategories.prop_1_35_1
  {R : Type u} [CommSemiring R]
  {H : Type v} [Semiring H] [Algebra R H] [hQH : QuasiHopfAlgebra R H] :
-- imply
  QuasiBialgebra.phiBetaSAlphaMap R H hQH.S.toLinearMap hQH.α_elem hQH.β_elem (hQH.Φ : H ⊗[R] (H ⊗[R] H)) = 1 ∧ QuasiBialgebra.phiInvSAlphaBetaSMap R H hQH.S.toLinearMap hQH.α_elem hQH.β_elem (↑hQH.Φ⁻¹ : H ⊗[R] (H ⊗[R] H)) = 1 :=
-- proof
  ⟨hQH.phi_beta_S_alpha, hQH.phiInv_S_alpha_beta_S⟩

/--
[Proposition_1_35_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Sec1_31_38_Props.lean)
-/
lemma TensorCategories.Proposition_1_35_1
  {R : Type u} [CommSemiring R]
  {H : Type v} [Semiring H] [Algebra R H] [hQH : QuasiHopfAlgebra R H] :
-- imply
  QuasiBialgebra.phiBetaSAlphaMap R H hQH.S.toLinearMap hQH.α_elem hQH.β_elem (hQH.Φ : H ⊗[R] (H ⊗[R] H)) = 1 ∧ QuasiBialgebra.phiInvSAlphaBetaSMap R H hQH.S.toLinearMap hQH.α_elem hQH.β_elem (↑hQH.Φ⁻¹ : H ⊗[R] (H ⊗[R] H)) = 1 :=
-- proof
  TensorCategories.prop_1_35_1 (R := R) (H := H)


-- created on 2026-10-23
-- updated on 2027-01-02
