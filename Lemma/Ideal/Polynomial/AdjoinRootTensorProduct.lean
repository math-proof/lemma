module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.RingTheory.Polynomial.AdjoinRootTensorProduct
open scoped TensorProduct
open Ideal
open AdjoinRoot
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[quotientInfAlgEquivPiQuotient_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma main
  [CommSemiring K] [CommRing R] [Algebra K R] [Finite ι]
  {I : ι → Ideal R}
  {r : R}
-- given
  (h : Pairwise fun i j => IsCoprime (I i) (I j)) :
-- imply
  quotientInfAlgEquivPiQuotient K R ι I h (Ideal.Quotient.mk _ r) =
    fun i ↦ Ideal.Quotient.mk (I i) r :=
-- proof
  rfl


/--
[quotientInfAlgEquivPiQuotient_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev Ideal.quotientInfAlgEquivPiQuotient_mk := @_root_.main


/--
[prodAlgEquiv_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma prodAlgEquiv_mk_path
  [Field K] [Fintype ι]
  {g : ι → Polynomial K}
  {p : Polynomial K}
-- given
  (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
-- imply
  prodAlgEquiv g hcop (AdjoinRoot.mk _ p) = fun i ↦ AdjoinRoot.mk (g i) p := by
-- proof
  classical
  rfl


/--
[prodAlgEquiv_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev AdjoinRoot.prodAlgEquiv_mk := @_root_.prodAlgEquiv_mk_path


/--
[prodAlgEquiv_root](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma prodAlgEquiv_root_path
  [Field K] [Fintype ι]
  {g : ι → Polynomial K}
-- given
  (hcop : Pairwise (fun i j => IsCoprime (g i) (g j))) :
-- imply
  prodAlgEquiv g hcop (AdjoinRoot.root _) = fun i ↦ AdjoinRoot.root (g i) := by
-- proof
  classical
  change prodAlgEquiv g hcop (AdjoinRoot.mk _ Polynomial.X) =
    fun i ↦ AdjoinRoot.mk (g i) Polynomial.X
  exact prodAlgEquiv_mk_path g hcop Polynomial.X


/--
[prodAlgEquiv_root](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev AdjoinRoot.prodAlgEquiv_root := @_root_.prodAlgEquiv_root_path


/--
[tensorProductAlgEquiv_mk_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma tensorProductAlgEquiv_mk_tmul_path
  [Field K] [Field K'] [Algebra K K']
  {f p : Polynomial K}
  {c : K'} :
-- imply
  letI := by
-- proof
  rfl


/--
[tensorProductAlgEquiv_mk_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev AdjoinRoot.tensorProductAlgEquiv_mk_tmul := @_root_.tensorProductAlgEquiv_mk_tmul_path


/--
[tensorProductAlgEquiv_root_tmul_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma tensorProductAlgEquiv_root_tmul_one_path
  [Field K] [Field K'] [Algebra K K']
  {f : Polynomial K} :
-- imply
  letI := by
-- proof
  change tensorProductAlgEquiv f (AdjoinRoot.mk f Polynomial.X ⊗ₜ[K] (1 : K')) =
    AdjoinRoot.mk (Polynomial.map (algebraMap K K') f) Polynomial.X
  rw [tensorProductAlgEquiv_mk_tmul_path, one_smul, Polynomial.map_X]


/--
[tensorProductAlgEquiv_root_tmul_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev AdjoinRoot.tensorProductAlgEquiv_root_tmul_one := @_root_.tensorProductAlgEquiv_root_tmul_one_path


/--
[tensorProductAlgEquivPi_mk_tmul_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma tensorProductAlgEquivPi_mk_tmul_apply_path
  [Field K] [Field K'] [Algebra K K'] [Fintype ι]
  {f p : Polynomial K}
  {g : ι → Polynomial K'}
  {c : K'}
  {i : ι}
-- given
  (hirr : ∀ i, Irreducible (g i))
  (hne : Pairwise fun i j => ¬Associated (g i) (g j))
  (hprod : Associated (Polynomial.map (algebraMap K K') f) (∏ i, g i)) :
-- imply
  letI := by
-- proof
  classical
  rfl


/--
[tensorProductAlgEquivPi_mk_tmul_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
public abbrev AdjoinRoot.tensorProductAlgEquivPi_mk_tmul_apply := @_root_.tensorProductAlgEquivPi_mk_tmul_apply_path


/--
[tensorProductAlgEquivPi_root_tmul_one_apply](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/Polynomial/AdjoinRootTensorProduct.lean)
-/
@[path]
private lemma tensorProductAlgEquivPi_root_tmul_one_apply_path
  [Field K] [Field K'] [Algebra K K'] [Fintype ι]
  {f : Polynomial K}
  {g : ι → Polynomial K'}
  {i : ι}
-- given
  (hirr : ∀ i, Irreducible (g i))
  (hne : Pairwise fun i j => ¬Associated (g i) (g j))
  (hprod : Associated (Polynomial.map (algebraMap K K') f) (∏ i, g i)) :
-- imply
  letI := by
-- proof
  change tensorProductAlgEquivPi f g hirr hne hprod
    (AdjoinRoot.mk f Polynomial.X ⊗ₜ[K] (1 : K')) i =
    AdjoinRoot.mk (g i) Polynomial.X
  rw [tensorProductAlgEquivPi_mk_tmul_apply_path, one_smul, Polynomial.map_X]


-- created on 2026-10-20
-- updated on 2026-12-30