module
import all Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part2

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.LocalityPrinciple.Part5

public section

open CategoryTheory AlgebraicTopologyI Finset BigOperators BarycentricSubdivision

namespace LocalityPrinciple

variable (X : TopCat.{0}) (𝒜 : Set (Set X))
/-- The geometric face inclusion of the $n$-simplex into the $(n+1)$-simplex agrees
with the map induced by `Fin.succAbove i` via the standard simplex functor. -/
lemma faceInclusion_eq_stdSimplex_map_succAbove (n : ℕ) (i : Fin (n + 2)) :
    faceInclusion n i =
    ⟨stdSimplex.map (Fin.succAbove i), stdSimplex.continuous_map _⟩ := by
  ext t j
  simp only [faceInclusion, ContinuousMap.coe_mk]
  change Fin.insertNth (α := fun _ => ℝ) i 0 t.1 j =
    (stdSimplex.map (Fin.succAbove i) t).1 j
  change _ = (FunOnFinite.linearMap ℝ ℝ (Fin.succAbove i)) t.1 j
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hj : j = i
  · subst hj
    rw [Fin.insertNth_apply_same]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_filter] at hx
    exact absurd hx.2 (Fin.succAbove_ne _ x)
  · have hj' : ∃ k, i.succAbove k = j :=
      Fin.exists_succAbove_eq hj

    obtain ⟨k, hk⟩ := hj'
    rw [show Fin.insertNth (α := fun _ => ℝ) i 0 t.1 j = t.1 k from by
      conv_lhs => rw [← hk]; rw [Fin.insertNth_apply_succAbove]]
    symm
    have h_filter : Finset.univ.filter (fun x => i.succAbove x = j) = {k} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hx => Fin.succAbove_right_injective (hx.trans hk.symm),
             fun hx => by rw [hx, hk]⟩
    rw [h_filter, Finset.sum_singleton]

set_option maxHeartbeats 800000 in
/-- Evaluating a finite sum of morphisms `ℤ ⟶ B` at `1 : ℤ` equals the sum of their
individual evaluations at `1`. A small bookkeeping lemma used to unfold sums of
`AddCommGrpCat`-morphisms. -/
lemma hom_finsum_apply_one {B : AddCommGrpCat} {n : ℕ}
    (f : Fin n → (AddCommGrpCat.of ℤ ⟶ B)) :
    (ConcreteCategory.hom (∑ i : Fin n, f i)) (1 : ℤ) =
    ∑ i : Fin n, (ConcreteCategory.hom (f i)) (1 : ℤ) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, AddCommGrpCat.hom_add_apply]
    congr 1
    exact ih (fun i => f i.succ)

set_option maxHeartbeats 400000 in
/-- The standard cosimplicial identity for face inclusions of the standard simplex:
composing face inclusions in two different orders yields the same map. This is the
combinatorial fact underlying $\partial \circ \partial = 0$. -/
theorem faceInclusion_comp_faceInclusion (n : ℕ)
    (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : (j : ℕ) ≤ (i : ℕ))
    (hj : j.val < n + 2) :
    (faceInclusion (n + 1) i.succ).comp (faceInclusion n (Fin.castLT j hj)) =
    (faceInclusion (n + 1) j).comp (faceInclusion n i) := by
  have heq : i.succ.succAbove ∘ (Fin.castLT j hj).succAbove = j.succAbove ∘ i.succAbove := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.coe_castLT]
    split_ifs <;> simp_all <;> omega
  simp only [faceInclusion_eq_stdSimplex_map_succAbove]
  ext t : 1
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_comp_apply, heq]

private noncomputable def simplexEquiv (X : TopCat.{0}) (n : ℕ) :
    SingularSimplex n X ≃ (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n)) := by
  let coordinates : C(Convexity.StdSimplex ℝ (Fin (n + 1)), ↥(stdSimplex ℝ (Fin (n + 1)))) :=
    ⟨fun t => ⟨t.weights, fun i => t.nonneg i, by
      exact (t.weights.sum_fintype (fun _ r => r) (fun _ => rfl)).symm.trans t.total⟩,
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous.subtype_mk _⟩
  let back : C(↥(stdSimplex ℝ (Fin (n + 1))), Convexity.StdSimplex ℝ (Fin (n + 1))) :=
    ⟨fun t => ⟨Finsupp.equivFunOnFinite.symm t.1, by intro i; simpa using t.2.1 i, by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simpa using t.2.2⟩, by
      rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff]
      simpa [Function.comp_def] using (continuous_subtype_val : Continuous (Subtype.val : ↥(stdSimplex ℝ (Fin (n+1))) → _))⟩
  let e : SingularSimplex n X ≃ C(Convexity.StdSimplex ℝ (Fin (n+1)), X) :=
    { toFun := fun σ => σ.comp coordinates
      invFun := fun σ => σ.comp back
      left_inv := by
        intro σ
        change C(↥(stdSimplex ℝ (Fin (n + 1))), X) at σ
        apply ContinuousMap.ext
        intro t
        change σ (coordinates (back t)) = σ t
        congr 1
      right_inv := by
        intro σ
        ext t : 1
        change σ (back (coordinates t)) = σ t
        congr 1
        apply (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).injective
        funext i
        simp [coordinates, back] }
  exact e.trans (TopCat.toSSetObjEquiv X (Opposite.op (SimplexCategory.mk n))).symm

/-- The map `singularChainsLift` from the free abelian group on singular simplices
to the categorical singular chain complex is surjective, obtained by exhibiting an
explicit section out of the coproduct. -/
theorem singularChainsLift_surjective (X : TopCat.{0}) (n : ℕ) :
    Function.Surjective (singularChainsLift X n) := by


  set β := (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))
  let e := simplexEquiv X n

  let section_hom : (∐ (fun _ : β => AddCommGrpCat.of ℤ) : AddCommGrpCat) ⟶
      AddCommGrpCat.of (FreeAbelianGroup (SingularSimplex n X)) :=
    Limits.Sigma.desc (fun b => AddCommGrpCat.ofHom {
      toFun := fun m => m • FreeAbelianGroup.of (e.symm b)
      map_zero' := zero_zsmul _
      map_add' := fun x y => add_zsmul (FreeAbelianGroup.of (e.symm b)) x y
    })

  let forward_hom : AddCommGrpCat.of (FreeAbelianGroup (SingularSimplex n X)) ⟶
      (∐ (fun _ : β => AddCommGrpCat.of ℤ) : AddCommGrpCat) :=
    AddCommGrpCat.ofHom (singularChainsLift X n)
  have h_comp : section_hom ≫ forward_hom = 𝟙 _ := by
    apply Limits.Sigma.hom_ext
    intro b
    simp only [section_hom, Limits.Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply AddCommGrpCat.ext
    intro m
    change (FreeAbelianGroup.lift (fun σ =>
        (Limits.Sigma.ι (fun _ : β => AddCommGrpCat.of ℤ) (e σ)) (1 : ℤ)))
        ((m : ℤ) • FreeAbelianGroup.of (e.symm b)) =
      (Limits.Sigma.ι (fun _ : β => AddCommGrpCat.of ℤ) b) (m : ℤ)
    rw [map_zsmul, FreeAbelianGroup.lift_apply_of, Equiv.apply_symm_apply,
        ← map_zsmul (ConcreteCategory.hom
          (Limits.Sigma.ι (fun _ : β => AddCommGrpCat.of ℤ) b)) m (1 : ℤ),
        zsmul_one]
    rfl
  intro y
  exact ⟨(ConcreteCategory.hom section_hom) y, ConcreteCategory.congr_hom h_comp y⟩

/-- Right-recursive formula for iterated endomorphisms: `f^(k+1) = f^k ≫ f`. -/
lemma endoPow_succ_right {C : ChainComplex AddCommGrpCat ℕ}
    (f : C ⟶ C) (k : ℕ) :
    endoPow f (k + 1) = endoPow f k ≫ f := by
  induction k with
  | zero =>
    simp only [endoPow_zero, endoPow_succ, Category.id_comp, Category.comp_id]
  | succ k ih =>
    conv_lhs => rw [endoPow_succ, ih, ← Category.assoc, ← endoPow_succ]

/-- The map `singularChainsLift` is injective; in fact it is an isomorphism, with
left inverse given by the coproduct descent that sends each `1 : ℤ` at index `b`
back to the generator `FreeAbelianGroup.of (e.symm b)`. -/
theorem singularChainsLift_injective (X : TopCat.{0}) (n : ℕ) :
    Function.Injective (singularChainsLift X n) := by
  set β := (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))
  let e := simplexEquiv X n

  let retract_hom : (∐ (fun _ : β => AddCommGrpCat.of ℤ) : AddCommGrpCat) ⟶
      AddCommGrpCat.of (FreeAbelianGroup (SingularSimplex n X)) :=
    Limits.Sigma.desc (fun b => AddCommGrpCat.ofHom {
      toFun := fun m => m • FreeAbelianGroup.of (e.symm b)
      map_zero' := zero_zsmul _
      map_add' := fun x y => add_zsmul (FreeAbelianGroup.of (e.symm b)) x y
    })
  let forward_hom : AddCommGrpCat.of (FreeAbelianGroup (SingularSimplex n X)) ⟶
      (∐ (fun _ : β => AddCommGrpCat.of ℤ) : AddCommGrpCat) :=
    AddCommGrpCat.ofHom (singularChainsLift X n)

  have h_left_inv : forward_hom ≫ retract_hom = 𝟙 _ := by
    apply AddCommGrpCat.ext
    intro x
    change (AddCommGrpCat.Hom.hom retract_hom)
        ((AddCommGrpCat.Hom.hom forward_hom) x) = x
    induction x using FreeAbelianGroup.induction_on' with
    | zero => simp [map_zero]
    | pure σ =>
      show (AddCommGrpCat.Hom.hom retract_hom)
          ((singularChainsLift X n) (FreeAbelianGroup.of σ)) =
        FreeAbelianGroup.of σ

      change (ConcreteCategory.hom retract_hom)
          ((FreeAbelianGroup.lift (fun σ =>
            (Limits.Sigma.ι (fun _ : β => AddCommGrpCat.of ℤ) (e σ)) (1 : ℤ)))
            (FreeAbelianGroup.of σ)) =
        FreeAbelianGroup.of σ
      rw [FreeAbelianGroup.lift_apply_of]


      show (ConcreteCategory.hom (Limits.Sigma.desc (fun b => AddCommGrpCat.ofHom {
          toFun := fun m => m • FreeAbelianGroup.of (e.symm b)
          map_zero' := zero_zsmul _
          map_add' := fun x y => add_zsmul (FreeAbelianGroup.of (e.symm b)) x y
        })))
        ((ConcreteCategory.hom (Limits.Sigma.ι (fun _ : β => AddCommGrpCat.of ℤ) (e σ))) 1) =
        FreeAbelianGroup.of σ
      have h_desc := ConcreteCategory.congr_hom
        (Limits.Sigma.ι_comp_desc (fun b => AddCommGrpCat.ofHom {
          toFun := fun m => m • FreeAbelianGroup.of (e.symm b)
          map_zero' := zero_zsmul _
          map_add' := fun x y => add_zsmul (FreeAbelianGroup.of (e.symm b)) x y
        }) (e σ)) (1 : ℤ)
      simp only [ConcreteCategory.comp_apply] at h_desc
      rw [h_desc]
      show (1 : ℤ) • FreeAbelianGroup.of (e.symm (e σ)) = FreeAbelianGroup.of σ
      rw [one_zsmul, Equiv.symm_apply_apply]
    | neg σ ih =>
      show (AddCommGrpCat.Hom.hom retract_hom)
          ((AddCommGrpCat.Hom.hom forward_hom) (-FreeAbelianGroup.of σ)) =
        -(FreeAbelianGroup.of σ)
      rw [map_neg, map_neg]
      exact congrArg (- ·) ih
    | add x y ihx ihy =>
      rw [map_add, map_add, ihx, ihy]
  exact Function.HasLeftInverse.injective
    ⟨AddCommGrpCat.Hom.hom retract_hom,
     fun x => ConcreteCategory.congr_hom h_left_inv x⟩

/-- Naturality of the singular boundary map under continuous maps: pushing forward a
chain along `f` commutes with taking the boundary. -/
lemma boundaryMap_map_comm_local {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : SingularChains (n + 1) X) :
    boundaryMap n Y (SingularChains.map f s) =
      SingularChains.map f (boundaryMap n X s) := by
  have h_eq : (boundaryMap n Y).comp (SingularChains.map f) =
      (SingularChains.map f).comp (boundaryMap n X) := by
    apply FreeAbelianGroup.lift_ext
    intro sigma
    show (boundaryMap n Y) (FreeAbelianGroup.of (SingularSimplex.map f sigma)) =
      (SingularChains.map f) ((boundaryMap n X) (FreeAbelianGroup.of sigma))
    unfold boundaryMap SingularChains.map SingularSimplex.map SingularSimplex.face
    erw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, map_sum]
    congr 1; ext i : 1
    erw [map_zsmul, FreeAbelianGroup.map_of_apply]
    rfl
  exact DFunLike.congr_fun h_eq s

end LocalityPrinciple
