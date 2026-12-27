/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section12.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section12.Part2
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Normed.Module.Convex
open Finset BigOperators Set Metric
open CategoryTheory
public section
noncomputable section
open AlgebraicTopology Limits
namespace BarycentricSubdivision
/-- The cone map `coneSingularSimplexFun b τ : Δ^{k+1} → Δ^n` is continuous. -/
private def coneSingularSimplex_continuous {n k : ℕ} (b : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (τ : stdSimplexTop k ⟶ stdSimplexTop n) :
    Continuous (coneSingularSimplexFun b τ) := by sorry

/-- The cone `b * τ : Δ^{k+1} → Δ^n` of a singular `k`-simplex `τ` of `Δ^n` over the
cone point `b`, as a morphism in `TopCat`. -/
def coneSingularSimplex {n k : ℕ} (b : Convexity.StdSimplex ℝ (Fin (n + 1)))
    (τ : stdSimplexTop k ⟶ stdSimplexTop n) :
    stdSimplexTop (k + 1) ⟶ stdSimplexTop n :=
  TopCat.ofHom ⟨coneSingularSimplexFun b τ, coneSingularSimplex_continuous b τ⟩

/-- The cone operator `b * (-) : S_k(Δ^n) → S_{k+1}(Δ^n)` sending each generator `τ`
to its cone `b * τ` over the chosen cone point `b ∈ Δ^n`, extended linearly. -/
def coneOperator {n : ℕ} (b : Convexity.StdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    (singularChainFunctorZ.obj (stdSimplexTop n)).X k ⟶
    (singularChainFunctorZ.obj (stdSimplexTop n)).X (k + 1) := by
  rw [chainGroup_eq_coprod]
  exact Sigma.desc (fun τ =>
    Sigma.ι (fun (_ : SingType (stdSimplexTop n) (k + 1)) => AddCommGrpCat.of ℤ)
      (ULift.up (coneSingularSimplex b τ.down)))


def coneCenter (n : ℕ) : Convexity.StdSimplex ℝ (Fin (n + 1)) :=
  ⟨Finsupp.equivFunOnFinite.symm (barycenter n).val, by
    intro i; exact (barycenter n).property.1 i, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa using (barycenter n).property.2⟩

/-- The subdivision `$ι_n ∈ S_n(Δ^n)` of the universal `n`-simplex, defined recursively:
in degree `0` it is the identity simplex, and in degree `n + 1` it is the cone
from the barycenter over the subdivision of the boundary `d ι_{n+1}`. This is the
inductive definition driving the construction of the subdivision operator
of Proposition 12.1. -/
def sdIota_elem : (n : ℕ) → ↑((singularChainFunctorZ.obj (stdSimplexTop n)).X n)
  | 0 => chainGenerator (identitySimplex 0)
  | n + 1 =>
    let idGen := chainGenerator (identitySimplex (n + 1))
    let boundary := ((singularChainFunctorZ.obj (stdSimplexTop (n + 1))).d (n + 1) n) idGen
    let sdBoundary := (sdDegreeWithElem (sdIota_elem n) (stdSimplexTop (n + 1))) boundary
    (coneOperator (coneCenter (n + 1)) n) sdBoundary

/-- The subdivision element `$ι_n`, packaged as the group homomorphism `ℤ → S_n(Δ^n)`
sending `1` to `$ι_n`. -/
def sdIotaHom (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶ (singularChainFunctorZ.obj (stdSimplexTop n)).X n :=
  AddCommGrpCat.ofHom
    ((zmultiplesHom ↑((singularChainFunctorZ.obj (stdSimplexTop n)).X n)) (sdIota_elem n))

/-- The component of the subdivision operator on the free generator indexed by `σ`:
it sends the generator to `σ_*($ι_n) ∈ S_n(X)`. -/
def sdSigmaComponent (X : TopCat.{0}) (n : ℕ) (σ : SingType X n) :
    AddCommGrpCat.of ℤ ⟶ (singularChainFunctorZ.obj X).X n :=
  sdIotaHom n ≫ (singularChainFunctorZ.map σ.down).f n

/-- The subdivision operator `$ : S_n(X) → S_n(X)` in degree `n`, assembled from its
components on free generators via the coproduct universal property. -/
def sdDegreeMap (X : TopCat.{0}) (n : ℕ) :
    (singularChainFunctorZ.obj X).X n ⟶ (singularChainFunctorZ.obj X).X n := by
  rw [chainGroup_eq_coprod]
  exact Sigma.desc (sdSigmaComponent X n)

/-- The subdivision operator commutes with the boundary on `S_*(Δ^n)`; that is, on the
standard simplex it is a chain map. This standard-simplex case is the seed from
which the general chain-map property is bootstrapped by naturality. -/
private def sdDegreeMap_comm_on_stdSimplex (n : ℕ) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    sdDegreeMap (stdSimplexTop n) i ≫ (singularChainFunctorZ.obj (stdSimplexTop n)).d i j =
    (singularChainFunctorZ.obj (stdSimplexTop n)).d i j ≫ sdDegreeMap (stdSimplexTop n) j := by sorry

set_option maxHeartbeats 3200000 in
/-- The subdivision operator `$` commutes with the boundary on `S_*(X)` for any
topological space `X`, so it is a chain map. This is the chain-map half of
Proposition 12.1, deduced from the standard-simplex case by naturality. -/
private def sdDegreeMap_comm (X : TopCat.{0}) (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    sdDegreeMap X i ≫ (singularChainFunctorZ.obj X).d i j =
    (singularChainFunctorZ.obj X).d i j ≫ sdDegreeMap X j := by
  apply Sigma.hom_ext _ _ _
  intro σ
  let g_i := (TopCat.toSSet.{0}.map σ.down).app (Opposite.op (SimplexCategory.mk i))
  have hg_i : g_i (identitySimplex i) = σ := by
    simp only [identitySimplex]; apply ULift.ext; change 𝟙 _ ≫ σ.down = σ.down; simp
  have hι_eq : Sigma.ι (fun _ => AddCommGrpCat.of ℤ) σ =
    Sigma.ι (fun (_ : SingType (stdSimplexTop i) i) => AddCommGrpCat.of ℤ) (identitySimplex i) ≫
      Sigma.map' g_i (fun _ => 𝟙 _) := by
    erw [Sigma.ι_comp_map', Category.id_comp, hg_i]
  erw [hι_eq, Category.assoc, Category.assoc]
  congr 1
  change (singularChainFunctorZ.map σ.down).f i ≫ sdDegreeMap X i ≫
    (singularChainFunctorZ.obj X).d i j =
    (singularChainFunctorZ.map σ.down).f i ≫ (singularChainFunctorZ.obj X).d i j ≫ sdDegreeMap X j
  set F := singularChainFunctorZ.map σ.down
  have nat_i : F.f i ≫ sdDegreeMap X i = sdDegreeMap (stdSimplexTop i) i ≫ F.f i := by
    change Sigma.map' g_i (fun _ => 𝟙 _) ≫ Sigma.desc (sdSigmaComponent X i) =
           Sigma.desc (sdSigmaComponent (stdSimplexTop i) i) ≫ Sigma.map' g_i (fun _ => 𝟙 _)
    apply Sigma.hom_ext _ _ _; intro τ
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc]
    erw [Sigma.ι_desc_assoc]
    simp only [sdSigmaComponent, Category.assoc]
    conv_lhs => rw [show (g_i τ).down = τ.down ≫ σ.down from rfl,
      singularChainFunctorZ.map_comp, HomologicalComplex.comp_f]
    erw [Category.assoc]; rfl
  let g_j := (TopCat.toSSet.{0}.map σ.down).app (Opposite.op (SimplexCategory.mk j))
  have nat_j : F.f j ≫ sdDegreeMap X j = sdDegreeMap (stdSimplexTop i) j ≫ F.f j := by
    change Sigma.map' g_j (fun _ => 𝟙 _) ≫ Sigma.desc (sdSigmaComponent X j) =
           Sigma.desc (sdSigmaComponent (stdSimplexTop i) j) ≫ Sigma.map' g_j (fun _ => 𝟙 _)
    apply Sigma.hom_ext _ _ _; intro τ
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc]
    erw [Sigma.ι_desc_assoc]
    simp only [sdSigmaComponent, Category.assoc]
    conv_lhs => rw [show (g_j τ).down = τ.down ≫ σ.down from rfl,
      singularChainFunctorZ.map_comp, HomologicalComplex.comp_f]
    erw [Category.assoc]; rfl
  have hFd := F.comm' i j hij
  have goal_eq : F.f i ≫ sdDegreeMap X i ≫ (singularChainFunctorZ.obj X).d i j =
    sdDegreeMap (stdSimplexTop i) i ≫ (singularChainFunctorZ.obj (stdSimplexTop i)).d i j ≫ F.f j := by
    conv_lhs => rw [← Category.assoc, nat_i]; erw [Category.assoc, hFd]
    rfl

  have goal_eq2 : F.f i ≫ (singularChainFunctorZ.obj X).d i j ≫ sdDegreeMap X j =
    (singularChainFunctorZ.obj (stdSimplexTop i)).d i j ≫ sdDegreeMap (stdSimplexTop i) j ≫ F.f j := by
    conv_lhs => rw [← Category.assoc, hFd, Category.assoc, nat_j]
    rfl
  erw [goal_eq, goal_eq2, ← Category.assoc, sdDegreeMap_comm_on_stdSimplex i i j hij, Category.assoc]

/-- The subdivision chain map `$ : S_*(X) → S_*(X)`, assembled from the degreewise
maps `sdDegreeMap X n` together with the boundary-commutation theorem. This is
the chain map of Proposition 12.1 for a fixed space `X`. -/
def sdChainMap (X : TopCat.{0}) :
    singularChainFunctorZ.obj X ⟶ singularChainFunctorZ.obj X where
  f := sdDegreeMap X
  comm' := sdDegreeMap_comm X

set_option maxHeartbeats 800000 in
/-- Naturality of the subdivision chain map in `X`: for `f : X → Y`, the squares
`f_* ∘ $_X = $_Y ∘ f_*` commute. This is the naturality assertion of
Proposition 12.1. -/
private def sdChainMap_naturality (X Y : TopCat.{0}) (f : X ⟶ Y) :
    singularChainFunctorZ.map f ≫ sdChainMap Y =
    sdChainMap X ≫ singularChainFunctorZ.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f, sdChainMap]
  let g := (TopCat.toSSet.{0}.map f).app (Opposite.op (SimplexCategory.mk n))
  change Sigma.map' g (fun _ => 𝟙 _) ≫ Sigma.desc (sdSigmaComponent Y n) =
         Sigma.desc (sdSigmaComponent X n) ≫ Sigma.map' g (fun _ => 𝟙 _)
  apply Sigma.hom_ext _ _ _
  intro σ
  erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc]
  erw [Sigma.ι_desc_assoc]
  simp only [sdSigmaComponent, Category.assoc]
  conv_lhs => rw [show (g σ).down = σ.down ≫ f from rfl,
    singularChainFunctorZ.map_comp, HomologicalComplex.comp_f]
  erw [Category.assoc]; rfl

/-- The subdivision operator as a natural transformation `$ : S_* ⟹ S_*` of singular
chain complex functors. This is the natural chain map of Proposition 12.1. -/
def subdivisionOperator : singularChainFunctorZ ⟶ singularChainFunctorZ where
  app X := sdChainMap X
  naturality X Y f := sdChainMap_naturality X Y f

/-- The element `T_n ∈ S_{n+1}(Δ^n)` defining the chain homotopy on the universal
`n`-simplex, constructed recursively: zero in degree `0`, and in degree `n + 1`
the cone from the barycenter over `$ι_{n+1} - ι_{n+1} - T(dι_{n+1})`. This is
the standard inductive recipe yielding `dh + hd = $ - 1`. -/
def sdHomotopyIota_elem : (n : ℕ) →
    ↑((singularChainFunctorZ.obj (stdSimplexTop n)).X (n + 1))
  | 0 => 0
  | n + 1 =>
    let idGen := chainGenerator (identitySimplex (n + 1))
    let sdElem := sdIota_elem (n + 1)
    let boundary :=
      ((singularChainFunctorZ.obj (stdSimplexTop (n + 1))).d (n + 1) n) idGen
    let T_boundary :=
      (homotopyDegreeWithElem (sdHomotopyIota_elem n) (stdSimplexTop (n + 1))) boundary
    let inner := sdElem - idGen - T_boundary
    (coneOperator (coneCenter (n + 1)) (n + 1)) inner

/-- The chain-homotopy element `T_n`, packaged as the group homomorphism
`ℤ → S_{n+1}(Δ^n)` sending `1` to `T_n`. -/
def sdHomotopyIotaHom (n : ℕ) :
    AddCommGrpCat.of ℤ ⟶ (singularChainFunctorZ.obj (stdSimplexTop n)).X (n + 1) :=
  AddCommGrpCat.ofHom
    ((zmultiplesHom ↑((singularChainFunctorZ.obj (stdSimplexTop n)).X (n + 1)))
      (sdHomotopyIota_elem n))

/-- The component of the chain homotopy on the free generator indexed by `σ`: it sends
the generator to `σ_*(T_n) ∈ S_{n+1}(X)`. -/
def sdHomotopySigmaComponent (X : TopCat.{0}) (n : ℕ) (σ : SingType X n) :
    AddCommGrpCat.of ℤ ⟶ (singularChainFunctorZ.obj X).X (n + 1) :=
  sdHomotopyIotaHom n ≫ (singularChainFunctorZ.map σ.down).f (n + 1)

/-- The chain homotopy `h : S_n(X) → S_{n+1}(X)` in degree `n`, assembled from its
components on the free generators of `S_n(X)`. -/
def sdHomotopyDegreeMap (X : TopCat.{0}) (n : ℕ) :
    (singularChainFunctorZ.obj X).X n ⟶ (singularChainFunctorZ.obj X).X (n + 1) := by
  rw [chainGroup_eq_coprod]
  exact Sigma.desc (sdHomotopySigmaComponent X n)

/-- The chain homotopy assembled into the family of maps required by Mathlib's
`Homotopy` structure: it equals `sdHomotopyDegreeMap` (up to a degree cast) when
`j = i + 1` and is zero otherwise. -/
def sdChainHomotopyHom (X : TopCat.{0}) (i j : ℕ) :
    (singularChainFunctorZ.obj X).X i ⟶ (singularChainFunctorZ.obj X).X j :=
  if h : (ComplexShape.down ℕ).Rel j i then
    sdHomotopyDegreeMap X i ≫ eqToHom (by congr 1)
  else 0

/-- Outside the relevant degree shift the chain homotopy vanishes. -/
private def sdChainHomotopyHom_zero (X : TopCat.{0}) (i j : ℕ)
    (h : ¬(ComplexShape.down ℕ).Rel j i) :
    sdChainHomotopyHom X i j = 0 := by
  unfold sdChainHomotopyHom
  rw [dif_neg h]

/-- On the standard simplex `Δ^i`, the chain homotopy identity `$ = dh + hd + id` holds
in degree `i`. This is the seed case from which the general identity is bootstrapped
by naturality. -/
private def sdChainHomotopyHom_comm_on_stdSimplex (i : ℕ) :
    (sdChainMap (stdSimplexTop i)).f i =
      dNext i (sdChainHomotopyHom (stdSimplexTop i)) +
        prevD i (sdChainHomotopyHom (stdSimplexTop i)) +
          HomologicalComplex.Hom.f (𝟙 (singularChainFunctorZ.obj (stdSimplexTop i))) i := by sorry

set_option maxHeartbeats 1600000 in
/-- The chain homotopy identity `$ = dh + hd + id` in every degree on `S_*(X)` for any
topological space `X`. This is the chain-homotopy half of Proposition 12.1:
`$` is chain-homotopic to the identity. -/
private def sdChainHomotopyHom_comm (X : TopCat.{0}) (i : ℕ) :
    (sdChainMap X).f i =
      dNext i (sdChainHomotopyHom X) + prevD i (sdChainHomotopyHom X) +
        HomologicalComplex.Hom.f (𝟙 (singularChainFunctorZ.obj X)) i := by

  apply Sigma.hom_ext _ _ _
  intro σ
  set F := singularChainFunctorZ.map σ.down
  have hnat_sd : F.f i ≫ (sdChainMap X).f i = (sdChainMap (stdSimplexTop i)).f i ≫ F.f i := by
    have := sdChainMap_naturality (stdSimplexTop i) X σ.down
    exact congr_fun (congr_arg HomologicalComplex.Hom.f this) i
  have hnat_T : ∀ a b, F.f a ≫ sdChainHomotopyHom X a b =
      sdChainHomotopyHom (stdSimplexTop i) a b ≫ F.f b := by
    intro a b
    unfold sdChainHomotopyHom
    split_ifs with h
    · have hab : a + 1 = b := h; subst hab
      simp only [eqToHom_refl, Category.comp_id]
      let g_a := (TopCat.toSSet.{0}.map σ.down).app (Opposite.op (SimplexCategory.mk a))
      change Sigma.map' g_a (fun _ => 𝟙 _) ≫ Sigma.desc (sdHomotopySigmaComponent X a) =
             Sigma.desc (sdHomotopySigmaComponent (stdSimplexTop i) a) ≫
               (singularChainFunctorZ.map σ.down).f (a + 1)
      apply Sigma.hom_ext _ _ _
      intro τ
      erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc]

      erw [Sigma.ι_desc_assoc]
      simp only [sdHomotopySigmaComponent, Category.assoc]
      conv_lhs => rw [show (g_a τ).down = τ.down ≫ σ.down from rfl,
        singularChainFunctorZ.map_comp, HomologicalComplex.comp_f]
      erw [Category.assoc]; rfl
    · simp only [Limits.comp_zero, Limits.zero_comp]; erw [Limits.zero_comp]; rfl
  have hdN : F.f i ≫ dNext i (sdChainHomotopyHom X) =
      dNext i (sdChainHomotopyHom (stdSimplexTop i)) ≫ F.f i := by
    rw [← dNext_comp_left F (sdChainHomotopyHom X) i,
        ← dNext_comp_right (sdChainHomotopyHom (stdSimplexTop i)) F i]
    congr 1; funext a b; exact hnat_T a b
  have hpD : F.f i ≫ prevD i (sdChainHomotopyHom X) =
      prevD i (sdChainHomotopyHom (stdSimplexTop i)) ≫ F.f i := by
    rw [← prevD_comp_left F (sdChainHomotopyHom X) i,
        ← prevD_comp_right (sdChainHomotopyHom (stdSimplexTop i)) F i]
    congr 1; funext a b; exact hnat_T a b

  let g := (TopCat.toSSet.{0}.map σ.down).app (Opposite.op (SimplexCategory.mk i))
  have hg : g (identitySimplex i) = σ := by
    simp only [identitySimplex]; apply ULift.ext; change 𝟙 _ ≫ σ.down = σ.down; simp
  have hι_eq : Sigma.ι (fun _ => AddCommGrpCat.of ℤ) σ =
    Sigma.ι (fun (_ : SingType (stdSimplexTop i) i) => AddCommGrpCat.of ℤ) (identitySimplex i) ≫
      Sigma.map' g (fun _ => 𝟙 _) := by
    erw [Sigma.ι_comp_map', Category.id_comp, hg]
  erw [hι_eq, Category.assoc, Category.assoc]
  congr 1
  show F.f i ≫ (sdChainMap X).f i =
    F.f i ≫ (dNext i (sdChainHomotopyHom X) + prevD i (sdChainHomotopyHom X) +
      HomologicalComplex.Hom.f (𝟙 (singularChainFunctorZ.obj X)) i)
  rw [Preadditive.comp_add, Preadditive.comp_add, hnat_sd, hdN, hpD]
  simp only [HomologicalComplex.id_f, Category.comp_id]
  rw [sdChainHomotopyHom_comm_on_stdSimplex i]
  simp only [HomologicalComplex.id_f, Preadditive.add_comp, Category.id_comp]
  erw [Preadditive.add_comp, Preadditive.add_comp, Category.id_comp]
  rfl

/-- The chain homotopy `h : $ ≃ id` on `S_*(X)`, packaged as a `Homotopy` between the
subdivision operator and the identity chain map. This is the explicit witness
behind Proposition 12.1. -/
def subdivisionChainHomotopy (X : TopCat.{0}) :
    Homotopy (subdivisionOperator.app X) (𝟙 (singularChainFunctorZ.obj X)) where
  hom := sdChainHomotopyHom X
  zero := sdChainHomotopyHom_zero X
  comm := sdChainHomotopyHom_comm X

end BarycentricSubdivision
end
