module
public import Def.v1.Atlas.AlgebraicGeometryI.code.DimensionProduct
open MvPolynomial


public abbrev ringKrullDim_tensorProduct_mvPolynomial_field
  [Field k]
  {n m : ℕ} :
-- imply
  ringKrullDim (TensorProduct k (MvPolynomial (Fin n) k) (MvPolynomial (Fin m) k)) = ↑n + ↑m := by
-- proof
  rw [dim_eq_of_ringEquiv (e := (mvPolynomialTensorAlgEquiv k n m).toRingEquiv),
    MvPolynomial.ringKrullDim_of_isNoetherianRing]
  simp

public abbrev ringKrullDim_tensorProduct_mvPolynomial_eq_add
  [Field k]
  {n m : ℕ} :
-- imply
  ringKrullDim (TensorProduct k (MvPolynomial (Fin n) k) (MvPolynomial (Fin m) k)) = ringKrullDim (MvPolynomial (Fin n) k) + ringKrullDim (MvPolynomial (Fin m) k) := by
-- proof
  rw [_root_.ringKrullDim_tensorProduct_mvPolynomial_field,
    ringKrullDim_mvPolynomial_field, ringKrullDim_mvPolynomial_field]

public abbrev ringKrullDim_eq_of_noetherNormalization
  [Field k]
  {R : Type u} [CommRing R] [Algebra k R]
  {s : ℕ}
  {g : MvPolynomial (Fin s) k →ₐ[k] R}
-- given
  (hinj : Function.Injective g)
  (hfin : g.Finite) :
-- imply
  ringKrullDim R = ↑s := by
-- proof
  let _ : Algebra (MvPolynomial (Fin s) k) R := g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial (Fin s) k) R := hfin
  have hdim : ringKrullDim R = ringKrullDim (MvPolynomial (Fin s) k) :=
    @FiniteMorphismDimension.ringKrullDim_eq_of_injective_finite
      (MvPolynomial (Fin s) k) R _ _ g.toRingHom.toAlgebra ‹_› hinj
  rw [hdim, ringKrullDim_mvPolynomial_field]

public abbrev ringKrullDim_fg_algebra_eq_nat
  [Field k]
  {R : Type u} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] :
-- imply
  ∃ s : ℕ, ringKrullDim R = ↑s := by
-- proof
  obtain ⟨s, g, h, h₀⟩ := exists_finite_inj_algHom_of_fg k R
  exact ⟨s, _root_.ringKrullDim_eq_of_noetherNormalization h h₀⟩

public abbrev Algebra.TensorProduct.map_injective_of_field
  [Field k]
  {A : Type u} [CommRing A] [Algebra k A]
  {B : Type v} [CommRing B] [Algebra k B]
  {C : Type w} [CommRing C] [Algebra k C]
  {D : Type x} [CommRing D] [Algebra k D]
  {f : A →ₐ[k] C}
  {g : B →ₐ[k] D}
-- given
  (hf : Function.Injective f)
  (hg : Function.Injective g) :
-- imply
  Function.Injective (Algebra.TensorProduct.map f g) := by
-- proof
  have hinj := TensorProduct.map_injective_of_flat_flat
    f.toLinearMap g.toLinearMap hf hg
  intro x y hxy
  exact hinj hxy

public abbrev ringKrullDim_tensorProduct_fg_algebra
  [Field k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Nontrivial A]
  {B : Type v} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Nontrivial B] [Nontrivial (TensorProduct k A B)] :
-- imply
  ringKrullDim (TensorProduct k A B) = ringKrullDim A + ringKrullDim B := by
-- proof
  obtain ⟨n, gA, h, h₀⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨m, gB, h₁, h₂⟩ := exists_finite_inj_algHom_of_fg k B
  have hdimA : ringKrullDim A = ↑n :=
    _root_.ringKrullDim_eq_of_noetherNormalization h h₀
  have hdimB : ringKrullDim B = ↑m :=
    _root_.ringKrullDim_eq_of_noetherNormalization h₁ h₂
  let f := Algebra.TensorProduct.map gA gB
  have hf_inj : Function.Injective f :=
    _root_.Algebra.TensorProduct.map_injective_of_field h h₁
  let e := mvPolynomialTensorAlgEquiv k n m
  let g : MvPolynomial (Fin (n + m)) k →ₐ[k] TensorProduct k A B :=
    f.comp e.symm.toAlgHom
  have hg_inj : Function.Injective g := hf_inj.comp e.symm.injective
  have hg_fin : g.Finite := by
    exact (RingHom.Finite.tensorProductMap h₀ h₂).comp
      (AlgHom.Finite.of_surjective e.symm.toAlgHom e.symm.surjective)
  have hdimAB : ringKrullDim (TensorProduct k A B) = ↑(n + m) :=
    _root_.ringKrullDim_eq_of_noetherNormalization hg_inj hg_fin
  rw [hdimAB, hdimA, hdimB]
  simp [Nat.cast_add]


/--
[ringKrullDim_tensorProduct_mvPolynomial_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma main
  [Field k]
  {n m : ℕ} :
-- imply
  ringKrullDim (TensorProduct k (MvPolynomial (Fin n) k) (MvPolynomial (Fin m) k)) = ↑n + ↑m :=
-- proof
  _root_.ringKrullDim_tensorProduct_mvPolynomial_field

/--
[ringKrullDim_tensorProduct_mvPolynomial_eq_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma ringKrullDim_tensorProduct_mvPolynomial_eq_add_path
  [Field k]
  {n m : ℕ} :
-- imply
  ringKrullDim (TensorProduct k (MvPolynomial (Fin n) k) (MvPolynomial (Fin m) k)) = ringKrullDim (MvPolynomial (Fin n) k) + ringKrullDim (MvPolynomial (Fin m) k) :=
-- proof
  _root_.ringKrullDim_tensorProduct_mvPolynomial_eq_add

/--
[ringKrullDim_eq_of_noetherNormalization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma ringKrullDim_eq_of_noetherNormalization_path
  [Field k]
  {R : Type u} [CommRing R] [Algebra k R]
  {s : ℕ}
  {g : MvPolynomial (Fin s) k →ₐ[k] R}
-- given
  (h : Function.Injective g)
  (h₀ : g.Finite) :
-- imply
  ringKrullDim R = ↑s :=
-- proof
  _root_.ringKrullDim_eq_of_noetherNormalization h h₀

/--
[ringKrullDim_fg_algebra_eq_nat](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma ringKrullDim_fg_algebra_eq_nat_path
  [Field k]
  {R : Type u} [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] :
-- imply
  ∃ s : ℕ, ringKrullDim R = ↑s :=
-- proof
  _root_.ringKrullDim_fg_algebra_eq_nat (k := k)

/--
[Algebra.TensorProduct.map_injective_of_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma map_injective_of_field_path
  [Field k]
  {A : Type u} [CommRing A] [Algebra k A]
  {B : Type v} [CommRing B] [Algebra k B]
  {C : Type w} [CommRing C] [Algebra k C]
  {D : Type x} [CommRing D] [Algebra k D]
  {f : A →ₐ[k] C}
  {g : B →ₐ[k] D}
-- given
  (h : Function.Injective f)
  (h₀ : Function.Injective g) :
-- imply
  Function.Injective (Algebra.TensorProduct.map f g) :=
-- proof
  _root_.Algebra.TensorProduct.map_injective_of_field h h₀

/--
[ringKrullDim_tensorProduct_fg_algebra](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/DimensionProduct.lean)
-/
@[path]
private lemma ringKrullDim_tensorProduct_fg_algebra_path
  [Field k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Nontrivial A]
  {B : Type v} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [Nontrivial B] [Nontrivial (TensorProduct k A B)] :
-- imply
  ringKrullDim (TensorProduct k A B) = ringKrullDim A + ringKrullDim B :=
-- proof
  _root_.ringKrullDim_tensorProduct_fg_algebra (k := k)


-- created on 2026-10-23
-- updated on 2026-12-15
