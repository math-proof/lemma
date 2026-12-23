module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section6
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Finset BigOperators AlgebraicTopologyI


/--
[SingularChains.map_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma main
  [TopologicalSpace X]
  {n : ℕ}
  {c : SingularChains n X} :
-- imply
  SingularChains.map (ContinuousMap.id X) c = c := by
-- proof
  show FreeAbelianGroup.map (SingularSimplex.map (ContinuousMap.id X)) c = c
  suffices h : (SingularSimplex.map (ContinuousMap.id X) :
    SingularSimplex n X → SingularSimplex n X) = _root_.id by
    rw [h, FreeAbelianGroup.map_id]; rfl
  funext σ; exact ContinuousMap.id_comp σ

/--
[singularSimplex_punit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma singularSimplex_punit_eq_path
  {n : ℕ}
  {σ τ : SingularSimplex n PUnit} :
-- imply
  σ = τ :=
-- proof
  ContinuousMap.ext fun _ => Subsingleton.elim _ _

/--
[singularChains_punit_eq_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma singularChains_punit_eq_smul_path
  {n : ℕ}
  {σ₀ : SingularSimplex n PUnit}
  {c : SingularChains n PUnit} :
-- imply
  ∃ m : ℤ, c = m • FreeAbelianGroup.of σ₀ := by
-- proof
  induction c using FreeAbelianGroup.induction_on with
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | of a =>
    exact ⟨1, by rw [one_smul, singularSimplex_punit_eq_path (σ := a) (τ := σ₀)]⟩
  | neg a =>
    exact ⟨-1, by rw [singularSimplex_punit_eq_path (σ := a) (τ := σ₀), neg_one_smul]⟩
  | add a b ha hb =>
    obtain ⟨m, rfl⟩ := ha; obtain ⟨k, rfl⟩ := hb
    exact ⟨m + k, by rw [add_smul]⟩

/--
[FreeAbelianGroup.smul_of_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma smul_of_eq_zero_path
  {a : T}
  {m : ℤ}
-- given
  (h : m • FreeAbelianGroup.of a = (0 : FreeAbelianGroup T)) :
-- imply
  m = 0 := by
-- proof
  have : (FreeAbelianGroup.lift (fun _ => (1 : ℤ))) (m • FreeAbelianGroup.of a) = 0 := by
    rw [h, map_zero]
  rw [map_zsmul, FreeAbelianGroup.lift_apply_of] at this
  simpa using this

/--
[alternating_sum_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma alternating_sum_range_path
  {N : ℕ} :
-- imply
  ∑ i < N, (-1 : ℤ) ^ i = if Odd N then 1 else 0 := by
-- proof
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Nat.Iio_eq_range, Finset.sum_range_succ, ← Nat.Iio_eq_range, ih]
    simp only [Nat.odd_add_one]
    if hk : Odd k then
      simp only [hk, not_true_eq_false, ite_true, ite_false]
      rw [hk.neg_one_pow]
      ring
    else
      simp only [hk, not_false_eq_true, ite_false, ite_true]
      rw [(Nat.not_odd_iff_even.mp hk).neg_one_pow]
      ring

/--
[alternating_sum_fin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma alternating_sum_fin_path
  {n : ℕ} :
-- imply
  (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) = if Odd n then 1 else 0 := by
-- proof
  rw [Fin.sum_univ_eq_sum_range, ← Nat.Iio_eq_range, alternating_sum_range_path]
  simp only [show Odd (n + 2) ↔ Odd n from
    ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩]

/--
[boundaryMap_punit_generator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma boundaryMap_punit_generator_path
  {n : ℕ}
  {σ : SingularSimplex (n + 1) PUnit}
  {σ₀ : SingularSimplex n PUnit} :
-- imply
  boundaryMap n PUnit (FreeAbelianGroup.of σ) = (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • FreeAbelianGroup.of σ₀ := by
-- proof
  show (FreeAbelianGroup.lift (fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianGroup.of (SingularSimplex.face i σ))) (FreeAbelianGroup.of σ) = _
  erw [FreeAbelianGroup.lift_apply_of]
  conv_rhs => rw [show (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • FreeAbelianGroup.of σ₀ =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianGroup.of σ₀
    by rw [← Finset.sum_smul]]
  simp_rw [singularSimplex_punit_eq_path (n := n) (τ := σ₀)]

/--
[punit_acyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
@[path]
private lemma punit_acyclic_path
  {n : ℕ}
  {c : SingularChains (n + 1) PUnit}
-- given
  (h : boundaryMap n PUnit c = 0) :
-- imply
  ∃ d : SingularChains (n + 2) PUnit, boundaryMap (n + 1) PUnit d = c := by
-- proof
  let σ₁ : SingularSimplex (n + 1) PUnit := ContinuousMap.const _ PUnit.unit
  let σ₀ : SingularSimplex n PUnit := ContinuousMap.const _ PUnit.unit
  let σ₂ : SingularSimplex (n + 2) PUnit := ContinuousMap.const _ PUnit.unit
  obtain ⟨m, rfl⟩ := singularChains_punit_eq_smul_path (n := n + 1) (σ₀ := σ₁) (c := c)
  have hbd := boundaryMap_punit_generator_path (n := n) (σ := σ₁) (σ₀ := σ₀)
  have hc2 : m * (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) = 0 := by
    have h1 : (boundaryMap n PUnit) (m • FreeAbelianGroup.of σ₁) =
      m • (boundaryMap n PUnit) (FreeAbelianGroup.of σ₁) := map_zsmul _ m _
    rw [h1, hbd] at h
    apply smul_of_eq_zero_path (a := σ₀) (m := m * (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)))
    rw [mul_comm, mul_smul]
    have := (smul_comm (m : ℤ)
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) (FreeAbelianGroup.of σ₀)).symm
    exact this ▸ h
  rw [alternating_sum_fin_path] at hc2
  if hn : Odd n then
    simp only [hn, ite_true, mul_one] at hc2
    rw [hc2, zero_smul]
    exact ⟨0, map_zero _⟩
  else
    have hbd2 := boundaryMap_punit_generator_path (n := n + 1) (σ := σ₂) (σ₀ := σ₁)
    refine ⟨m • FreeAbelianGroup.of σ₂, ?_⟩
    have h2 : (boundaryMap (n + 1) PUnit) (m • FreeAbelianGroup.of σ₂) =
      m • (boundaryMap (n + 1) PUnit) (FreeAbelianGroup.of σ₂) := map_zsmul _ m _
    rw [h2, hbd2]
    have hodd : Odd (n + 1) := Nat.odd_add_one.mpr hn
    simp only [alternating_sum_fin_path, hodd, ite_true, one_smul]
    rfl

/--
[SingularChains.map_id](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.SingularChains.map_id
  {n : ℕ}
  {X : Type}
  [TopologicalSpace X]
  {c : SingularChains n X} :
-- imply
  SingularChains.map (ContinuousMap.id X) c = c :=
-- proof
  main (n := n) (X := X) (c := c)

/--
[singularSimplex_punit_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.singularSimplex_punit_eq
  {n : ℕ}
  {σ τ : SingularSimplex n PUnit} :
-- imply
  σ = τ :=
-- proof
  singularSimplex_punit_eq_path (n := n) (σ := σ) (τ := τ)

/--
[singularChains_punit_eq_smul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.singularChains_punit_eq_smul
  {n : ℕ}
  {σ₀ : SingularSimplex n PUnit}
  {c : SingularChains n PUnit} :
-- imply
  ∃ m : ℤ, c = m • FreeAbelianGroup.of σ₀ :=
-- proof
  singularChains_punit_eq_smul_path (n := n) (σ₀ := σ₀) (c := c)

/--
[FreeAbelianGroup.smul_of_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.FreeAbelianGroup.smul_of_eq_zero
  {a : T}
  {m : ℤ}
-- given
  (h : m • FreeAbelianGroup.of a = (0 : FreeAbelianGroup T)) :
-- imply
  m = 0 :=
-- proof
  smul_of_eq_zero_path (a := a) (m := m) h

/--
[alternating_sum_range](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.alternating_sum_range
  {N : ℕ} :
-- imply
  ∑ i < N, (-1 : ℤ) ^ i = if Odd N then 1 else 0 :=
-- proof
  by simpa only [Nat.Iio_eq_range] using alternating_sum_range_path (N := N)

/--
[alternating_sum_fin](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.alternating_sum_fin
  {n : ℕ} :
-- imply
  (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) = if Odd n then 1 else 0 :=
-- proof
  alternating_sum_fin_path (n := n)

/--
[boundaryMap_punit_generator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.boundaryMap_punit_generator
  {n : ℕ}
  {σ : SingularSimplex (n + 1) PUnit}
  {σ₀ : SingularSimplex n PUnit} :
-- imply
  boundaryMap n PUnit (FreeAbelianGroup.of σ) = (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • FreeAbelianGroup.of σ₀ :=
-- proof
  boundaryMap_punit_generator_path (n := n) (σ := σ) (σ₀ := σ₀)

/--
[punit_acyclic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/ConeAcyclicity.lean)
-/
public abbrev AlgebraicTopologyI.punit_acyclic
  {n : ℕ}
  {c : SingularChains (n + 1) PUnit}
-- given
  (hc : boundaryMap n PUnit c = 0) :
-- imply
  ∃ d : SingularChains (n + 2) PUnit, boundaryMap (n + 1) PUnit d = c :=
-- proof
  punit_acyclic_path (n := n) (c := c) hc


-- created on 2026-10-23
-- updated on 2026-12-23
