module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.NumberField.Completion.FinitePlacesOverTensorProduct
open scoped NumberField
open TensorProduct
open IsDedekindDomain HeightOneSpectrum
open scoped IsDedekindDomain.HeightOneSpectrum.CompletionTensorProduct


/--
[completionTensorProductComponent_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/FinitePlacesOverTensorProduct.lean)
-/
@[path]
private lemma completionTensorProductComponent_tmul_aux
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)}
  {w : v.placesOver L}
  {x : v.adicCompletion K}
  {y : L} :
-- imply
  completionTensorProductComponent v w (x ⊗ₜ[K] y) =
    Algebra.algHom (v.adicCompletion K) (v.adicCompletion K)
    (w.val.adicCompletion L) x * Algebra.algHom K L _ y :=
-- proof
  rfl

/--
[completionTensorProductMap_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/FinitePlacesOverTensorProduct.lean)
-/
@[path]
private lemma completionTensorProductMap_apply_aux
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)}
  {t : v.adicCompletion K ⊗[K] L}
  {w : v.placesOver L} :
-- imply
  completionTensorProductMap v t w = completionTensorProductComponent v w t :=
-- proof
  rfl

/--
[completionTensorProductMap_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/FinitePlacesOverTensorProduct.lean)
-/
@[path]
private lemma completionTensorProductMap_tmul_aux
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)}
  {x : v.adicCompletion K}
  {y : L}
  {w : v.placesOver L} :
-- imply
  completionTensorProductMap v (x ⊗ₜ[K] y) w =
    Algebra.algHom (v.adicCompletion K) (v.adicCompletion K)
    (w.val.adicCompletion L) x * Algebra.algHom K L _ y :=
-- proof
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 800000 in
/--
[completionTensorProductMap_pi_eval](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/NumberField/Completion/FinitePlacesOverTensorProduct.lean)
-/
@[path]
private lemma main
  [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)}
  (w : v.placesOver L) :
-- imply
  (Pi.evalAlgHom (v.adicCompletion K)
    (fun w : v.placesOver L => w.val.adicCompletion L) w).comp
    (completionTensorProductMap (K := K) (L := L) v) =
    completionTensorProductComponent v w := by
-- proof
  ext t
  rfl


-- created on 2026-10-20
-- updated on 2026-12-05
