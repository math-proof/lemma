module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AlgebraNotes.code.GaloisTheory
open GaloisTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[card_aut_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma main
  {F E : Type*}
  [Field F]
  [Field E]
  [Algebra F E]
  [FiniteDimensional F E] :
-- imply
  Nat.card (E ≃ₐ[F] E) ≤ Module.finrank F E := by
-- proof
  rw [Nat.card_eq_fintype_card]
  exact AlgEquiv.card_le


/--
[card_aut_le_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.card_aut_le_finrank := @_root_.main



/--
[isGalois_iff_card_aut_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma isGalois_iff_card_aut_eq_finrank_path
  {F E : Type*}
  [Field F]
  [Field E]
  [Algebra F E]
  [FiniteDimensional F E] :
-- imply
  IsGalois F E ↔ Nat.card (E ≃ₐ[F] E) = Module.finrank F E :=
-- proof
  ⟨fun _ => IsGalois.card_aut_eq_finrank F E,
    fun h => IsGalois.of_card_aut_eq_finrank F E h⟩


/--
[isGalois_iff_card_aut_eq_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.isGalois_iff_card_aut_eq_finrank := @_root_.isGalois_iff_card_aut_eq_finrank_path



/--
[galois_group_size](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma galois_group_size_path
  {F E : Type*}
  [Field F]
  [Field E]
  [Algebra F E]
  [FiniteDimensional F E]
  [Algebra.IsSeparable F E] :
-- imply
  (Nat.card (E ≃ₐ[F] E) ≤ Module.finrank F E) ∧ (IsGalois F E ↔ Nat.card (E ≃ₐ[F] E) = Module.finrank F E) :=
-- proof
  ⟨main, isGalois_iff_card_aut_eq_finrank_path⟩


/--
[galois_group_size](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.galois_group_size := @_root_.galois_group_size_path



/--
[symmetric_polynomial_in_esymm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma symmetric_polynomial_in_esymm_path
  {F : Type*}
  [Field F]
  {P : Polynomial F}
  {n : ℕ}
  {f : MvPolynomial (Fin n) F}
  {α : Fin n → F}
-- given
  (hP : P.Monic)
  (hsplit : P.Splits)
  (hn : P.natDegree = n)
  (hf : f.IsSymmetric)
  (hα : P = ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))) :
-- imply
  ∃ q : MvPolynomial (Fin n) F, MvPolynomial.eval α f = MvPolynomial.eval (fun i : Fin n => (-1 : F) ^ (i.val + 1) * P.coeff (n - (i.val + 1))) q := by
-- proof
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  set q := (MvPolynomial.esymmAlgEquiv (Fin n) F hcard).symm ⟨f, hf⟩
  refine ⟨q, ?_⟩
  have hfq : f = (MvPolynomial.aeval
    (fun i : Fin n => MvPolynomial.esymm (Fin n) F (i.val + 1))) q := by
    have h1 : ((MvPolynomial.esymmAlgEquiv (Fin n) F hcard) q).val = f := by
      simp [q, AlgEquiv.apply_symm_apply]
    rw [← h1]
    change ((MvPolynomial.esymmAlgHom (Fin n) F n) q).val = _
    exact MvPolynomial.esymmAlgHom_apply (σ := Fin n) q
  suffices h : ∀ i : Fin n,
    MvPolynomial.eval α (MvPolynomial.esymm (Fin n) F (i.val + 1)) =
      (-1 : F) ^ (i.val + 1) * P.coeff (n - (i.val + 1)) by
    rw [hfq]
    have key : (MvPolynomial.eval α).comp (MvPolynomial.aeval
      (fun i : Fin n => MvPolynomial.esymm (Fin n) F (i.val + 1))).toRingHom =
      MvPolynomial.eval
        (fun i : Fin n => (-1 : F) ^ (i.val + 1) * P.coeff (n - (i.val + 1))) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [MvPolynomial.eval_C]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X, MvPolynomial.eval_X]
        exact h i
    exact RingHom.congr_fun key q
  intro i
  have hesymm : MvPolynomial.eval α (MvPolynomial.esymm (Fin n) F (i.val + 1)) =
    (Finset.univ.val.map α).esymm (i.val + 1) := by
    have := MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) F (i.val + 1) α
    rwa [MvPolynomial.aeval_def] at this
  rw [hesymm]
  have hroots : P.roots = Finset.univ.val.map α := by
    rw [hα, Finset.prod_eq_multiset_prod]
    conv_lhs =>
      rw [show Multiset.map (fun i => Polynomial.X - Polynomial.C (α i)) Finset.univ.val =
        Multiset.map (fun a => Polynomial.X - Polynomial.C a) (Finset.univ.val.map α) from by
          rw [Multiset.map_map]; rfl]
    exact Polynomial.roots_multiset_prod_X_sub_C _
  rw [← hroots]
  have hi_le : n - (i.val + 1) ≤ P.natDegree := by omega
  have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hsplit hi_le
  rw [hP.leadingCoeff, one_mul] at hvieta
  have hsub : P.natDegree - (n - (i.val + 1)) = i.val + 1 := by omega
  rw [hsub] at hvieta
  rw [hvieta, ← mul_assoc, ← pow_add]
  simp


/--
[symmetric_polynomial_in_esymm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.symmetric_polynomial_in_esymm := @_root_.symmetric_polynomial_in_esymm_path



/--
[all_minpoly_split_in_splitting_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma all_minpoly_split_in_splitting_field_path
  {F : Type*}
  [Field F]
  {p : Polynomial F}
  {α : p.SplittingField} :
-- imply
  (Polynomial.map (algebraMap F p.SplittingField) (minpoly F α)).Splits := by
-- proof
  have : Normal F p.SplittingField := Polynomial.SplittingField.instNormal p
  exact Normal.splits inferInstance α


/--
[all_minpoly_split_in_splitting_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.all_minpoly_split_in_splitting_field := @_root_.all_minpoly_split_in_splitting_field_path



/--
[s5_not_solvable_and_a5_simple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma s5_not_solvable_and_a5_simple_path :
-- imply
  ¬Group.IsSolvable (Equiv.Perm (Fin 5)) ∧ IsSimpleGroup (alternatingGroup (Fin 5)) :=
-- proof
  ⟨Equiv.Perm.not_isSolvable_fin_5, alternatingGroup.isSimpleGroup (by simp)⟩


/--
[s5_not_solvable_and_a5_simple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.s5_not_solvable_and_a5_simple := @_root_.s5_not_solvable_and_a5_simple_path



/--
[symmetric_group_not_solvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma symmetric_group_not_solvable_path
  {n : ℕ}
-- given
  (hn : 5 ≤ n) :
-- imply
  ¬Group.IsSolvable (Equiv.Perm (Fin n)) := by
-- proof
  apply Equiv.Perm.not_isSolvable
  rw [Cardinal.mk_fin]
  exact_mod_cast hn


/--
[symmetric_group_not_solvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
public abbrev GaloisTheory.symmetric_group_not_solvable := @_root_.symmetric_group_not_solvable_path



/--
[not_solvableByRad_of_gal_iso_S5](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/GaloisTheory.lean)
-/
@[path]
private lemma not_solvableByRad_of_gal_iso_S5_path
  {F E : Type*}
  [Field F]
  [Field E]
  [Algebra F E]
  {p : Polynomial F}
  {x : E}
-- given
  (hp : Irreducible p)
  (hiso : Polynomial.Gal p ≃* Equiv.Perm (Fin 5))
  (hpx : Polynomial.aeval x p = 0) :
-- imply
  x ∉ solvableByRad F E := by
-- proof
  intro hx
  have hsol : Group.IsSolvable (Polynomial.Gal p) := isSolvable_gal_of_irreducible hx hp hpx
  have : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    Group.isSolvable_of_surjective (f := hiso.toMonoidHom) hiso.surjective
  exact Equiv.Perm.not_isSolvable_fin_5 this


-- created on 2026-10-23
-- updated on 2026-12-30