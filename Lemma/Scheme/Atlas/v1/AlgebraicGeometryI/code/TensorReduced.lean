module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Algebra TensorProduct


/--
[Algebra.isGeometricallyReduced_of_isAlgClosed_of_isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TensorReduced.lean)
-/
@[path]
private lemma main
  [Field k]
  [IsAlgClosed k]
  [CommRing A]
  [Algebra k A]
  [IsReduced A] :
-- imply
  Algebra.IsGeometricallyReduced k A := by
-- proof
  rw [Algebra.isGeometricallyReduced_field_iff]
  let φ : AlgebraicClosure k →ₐ[k] k := IsAlgClosed.lift
  let ψ : (AlgebraicClosure k) ⊗[k] A →ₐ[k] A :=
    (Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map φ (AlgHom.id k A))
  apply isReduced_of_injective ψ
  intro x y hxy
  have h1 := (Algebra.TensorProduct.lid k A).injective
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := A)
    (φ.toLinearMap) (RingHom.injective φ.toRingHom)
  apply h2; apply h1; exact hxy
set_option backward.isDefEq.respectTransparency false in

/--
[exists_algHom_ne_zero_of_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TensorReduced.lean)
-/
@[path]
private lemma exists_algHom_ne_zero_of_ne_zero_path
  [Field k]
  [IsAlgClosed k]
  [CommRing A]
  [Algebra k A]
  [Algebra.FiniteType k A]
  [IsReduced A]
  [Nontrivial A]
  {a : A}
-- given
  (h : a ≠ 0) :
-- imply
  ∃ φ : A →ₐ[k] k, φ a ≠ 0 := by
-- proof
  have : IsJacobsonRing A := @isJacobsonRing_of_finiteType k A _ _ _ _ _
  obtain ⟨m, hm, ham⟩ : ∃ m : Ideal A, m.IsMaximal ∧ a ∉ m := by
    by_contra hne; push Not at hne
    have hmem : a ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mem_sInf.mpr (fun m ⟨_, hm⟩ => hne m hm)
    rw [← Ideal.radical_eq_jacobson] at hmem
    change a ∈ nilradical A at hmem
    rw [nilradical_eq_zero] at hmem
    exact h (by simpa using hmem)
  have := hm
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType k (A ⧸ m) := Algebra.FiniteType.quotient k m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  have : Algebra.IsAlgebraic k (A ⧸ m) := Algebra.IsIntegral.isAlgebraic
  let lift : (A ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  use lift.comp (Ideal.Quotient.mkₐ k m)
  intro h
  apply ham
  have : Ideal.Quotient.mkₐ k m a = 0 :=
    (RingHom.injective lift.toRingHom) (by simpa [AlgHom.comp_apply] using h)
  rwa [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this
set_option maxHeartbeats 400000 in

/--
[repr_eval_eq_phi_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TensorReduced.lean)
-/
@[path]
private lemma repr_eval_eq_phi_coeff_path
  [Field k]
  [CommRing A]
  [CommRing B]
  [Algebra k A]
  [Algebra k B]
  [DecidableEq ι]
  {b : Module.Basis ι k B}
  {φ : A →ₐ[k] k}
  {x : A ⊗[k] B}
  {j : ι}
  {e : A ⊗[k] B ≃ₗ[k] (ι →₀ A)}
-- given
  (h : e = (TensorProduct.congr (LinearEquiv.refl k A) b.repr).trans (TensorProduct.finsuppScalarRight k k A ι)) :
-- imply
  b.repr (((Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k B))) x) j = φ (e x j) := by
-- proof
  subst h
  induction x using TensorProduct.inductionOn with
  | tmul a bv =>
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, finsuppScalarRight_apply_tmul_apply]
    change b.repr (φ a • bv) j = φ (b.repr bv j • a)
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  | add x y ihx ihy =>
    simp only [map_add, Finsupp.add_apply] at ihx ihy ⊢
    rw [ihx, ihy]
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in

/--
[tensorProduct_isReduced_of_isAlgClosed_finiteType](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TensorReduced.lean)
-/
@[path]
private lemma tensorProduct_isReduced_of_isAlgClosed_finiteType_path
  [Field k]
  [IsAlgClosed k]
  [CommRing A]
  [CommRing B]
  [Algebra k A]
  [Algebra k B]
  [IsReduced A]
  [IsReduced B]
  [Algebra.FiniteType k A] :
-- imply
  IsReduced (A ⊗[k] B) := by
-- proof
  rw [isReduced_iff]
  intro x ⟨n, hxn⟩
  have heval : ∀ φ : A →ₐ[k] k,
    ((Algebra.TensorProduct.lid k B).toAlgHom.comp
      (Algebra.TensorProduct.map φ (AlgHom.id k B))) x = 0 := by
    intro φ
    let ψ := (Algebra.TensorProduct.lid k B).toAlgHom.comp
      (Algebra.TensorProduct.map φ (AlgHom.id k B))
    exact IsReduced.eq_zero _ ⟨n, by simp [← map_pow, hxn, map_zero]⟩
  if hA : Nontrivial A then
    let ι := Module.Free.ChooseBasisIndex k B
    let b := Module.Free.chooseBasis k B
    let tensorIso : A ⊗[k] B ≃ₗ[k] (ι →₀ A) :=
      (TensorProduct.congr (LinearEquiv.refl k A) b.repr).trans
        (TensorProduct.finsuppScalarRight k k A ι)
    suffices h : tensorIso x = 0 from tensorIso.injective (h.trans (map_zero _).symm)
    ext i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hfi
    obtain ⟨φ, hφ⟩ := exists_algHom_ne_zero_of_ne_zero_path (k := k) (A := A) hfi
    have h0 := heval φ
    have hkey := repr_eval_eq_phi_coeff_path (b := b) (φ := φ) (x := x) (j := i)
      (e := tensorIso) rfl
    rw [h0, map_zero, Finsupp.zero_apply] at hkey
    exact hφ hkey.symm
  else
    rw [not_nontrivial_iff_subsingleton] at hA
    have : Subsingleton (A ⊗[k] B) := Unique.instSubsingleton (α := A ⊗[k] B)
    exact Subsingleton.eq_zero x
set_option backward.isDefEq.respectTransparency false in

/--
[tensor_product_reduced_of_algClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/TensorReduced.lean)
-/
@[path]
private lemma tensor_product_reduced_of_algClosed_path
  [Field k]
  [IsAlgClosed k]
  [CommRing A]
  [Algebra k A]
  [IsReduced A]
  [CommRing B]
  [Algebra k B]
  [IsReduced B] :
-- imply
  IsReduced (A ⊗[k] B) := by
-- proof
  suffices h : IsReduced (B ⊗[k] A) by
    exact isReduced_of_injective (Algebra.TensorProduct.comm k A B)
      (Algebra.TensorProduct.comm k A B).injective
  apply IsReduced.tensorProduct_of_flat_of_forall_fg
  intro D hD
  have : Algebra.FiniteType k D := D.fg_iff_finiteType.mp hD
  have : IsReduced D := isReduced_of_injective (Subalgebra.val D) Subtype.val_injective
  have : IsReduced (D ⊗[k] B) :=
    tensorProduct_isReduced_of_isAlgClosed_finiteType_path (k := k) (A := D) (B := B)
  exact isReduced_of_injective (Algebra.TensorProduct.comm k B D)
    (Algebra.TensorProduct.comm k B D).injective


public abbrev Algebra.isGeometricallyReduced_of_isAlgClosed_of_isReduced
  {k : Type*}
  [Field k]
  [IsAlgClosed k]
  {A : Type*}
  [CommRing A]
  [Algebra k A]
  [IsReduced A] :
-- imply
  Algebra.IsGeometricallyReduced k A :=
-- proof
  main (k := k) (A := A)

public abbrev exists_algHom_ne_zero_of_ne_zero
  {k : Type*}
  [Field k]
  [IsAlgClosed k]
  {A : Type*}
  [CommRing A]
  [Algebra k A]
  [Algebra.FiniteType k A]
  [IsReduced A]
  [Nontrivial A]
  {a : A}
-- given
  (ha : a ≠ 0) :
-- imply
  ∃ φ : A →ₐ[k] k, φ a ≠ 0 :=
-- proof
  exists_algHom_ne_zero_of_ne_zero_path (k := k) (A := A) (a := a) ha

public abbrev repr_eval_eq_phi_coeff
  [Field k]
  [CommRing A]
  [CommRing B]
  [Algebra k A]
  [Algebra k B]
  [DecidableEq ι]
  {b : Module.Basis ι k B}
  {φ : A →ₐ[k] k}
  {x : A ⊗[k] B}
  {j : ι}
  {tensorIso : A ⊗[k] B ≃ₗ[k] (ι →₀ A)}
-- given
  (htiso : tensorIso = (TensorProduct.congr (LinearEquiv.refl k A) b.repr).trans (TensorProduct.finsuppScalarRight k k A ι)) :
-- imply
  b.repr (((Algebra.TensorProduct.lid k B).toAlgHom.comp (Algebra.TensorProduct.map φ (AlgHom.id k B))) x) j = φ (tensorIso x j) :=
-- proof
  repr_eval_eq_phi_coeff_path (k := k) (ι := ι) (A := A) (B := B) (b := b) (φ := φ)
    (x := x) (j := j) (e := tensorIso) htiso

public abbrev tensorProduct_isReduced_of_isAlgClosed_finiteType
  {k : Type*}
  [Field k]
  [IsAlgClosed k]
  {A B : Type*}
  [CommRing A]
  [CommRing B]
  [Algebra k A]
  [Algebra k B]
  [IsReduced A]
  [IsReduced B]
  [Algebra.FiniteType k A] :
-- imply
  IsReduced (A ⊗[k] B) :=
-- proof
  tensorProduct_isReduced_of_isAlgClosed_finiteType_path (k := k) (A := A) (B := B)

public abbrev tensor_product_reduced_of_algClosed
  {k : Type*}
  [Field k]
  [IsAlgClosed k]
  {A : Type*}
  [CommRing A]
  [Algebra k A]
  [IsReduced A]
  {B : Type*}
  [CommRing B]
  [Algebra k B]
  [IsReduced B] :
-- imply
  IsReduced (A ⊗[k] B) :=
-- proof
  tensor_product_reduced_of_algClosed_path (k := k) (A := A) (B := B)


-- created on 2026-10-23
-- updated on 2026-12-17
