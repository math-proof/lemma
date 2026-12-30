module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.SerreDualityTate.Part3
open SerreDualityTate SerreDualityTate.TateDualitySetup
open CanonicalSheafCurves RiemannRochCurves SerreDualityP1
open SheafCohCurvesFiniteness CohomologyP1 SheafCohomology
open SerreDualityCurves
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[cechH0_eq_inf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma main
  {k : Type*}
  [Field k]
  {k}
  {S : TateDualitySetup k} :
-- imply
  S.cechH0 = S.V₁ ⊓ S.V₂ :=
-- proof
  rfl


/--
[cechH0_eq_inf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.TateDualitySetup.cechH0_eq_inf := @_root_.main


/--
[dual_H0_eq_annihilator_sup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma dual_H0_eq_annihilator_sup_path
  [Field k]
  {S : TateDualitySetup k} :
-- imply
  S.dual.cechH0 = (S.V₁ ⊔ S.V₂).dualAnnihilator := by
-- proof
  show S.V₁.dualAnnihilator ⊓ S.V₂.dualAnnihilator = (S.V₁ ⊔ S.V₂).dualAnnihilator
  exact (Submodule.dualAnnihilator_sup_eq S.V₁ S.V₂).symm


/--
[dual_H0_eq_annihilator_sup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.dual_H0_eq_annihilator_sup := @_root_.dual_H0_eq_annihilator_sup_path


/--
[annihilator_inf_contains_sup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma annihilator_inf_contains_sup_path
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {W₁ W₂ : Submodule k V} :
-- imply
  W₁.dualAnnihilator ⊔ W₂.dualAnnihilator ≤ (W₁ ⊓ W₂).dualAnnihilator :=
-- proof
  Submodule.sup_dualAnnihilator_le_inf W₁ W₂


/--
[annihilator_inf_contains_sup](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.annihilator_inf_contains_sup := @_root_.annihilator_inf_contains_sup_path


/--
[annihilator_inf_eq_sup_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma annihilator_inf_eq_sup_field_path
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {W₁ W₂ : Submodule k V} :
-- imply
  (W₁ ⊓ W₂).dualAnnihilator = W₁.dualAnnihilator ⊔ W₂.dualAnnihilator :=
-- proof
  Subspace.dualAnnihilator_inf_eq W₁ W₂


/--
[annihilator_inf_eq_sup_field](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.annihilator_inf_eq_sup_field := @_root_.annihilator_inf_eq_sup_field_path


/--
[residue_annihilator_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma residue_annihilator_property_path
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {V₁ V₁' : Submodule k V}
  {φ : V →ₗ[k] Module.Dual k V}
-- given
  (h_zero : ∀ v ∈ V₁, ∀ w ∈ V₁', φ w v = 0) :
-- imply
  V₁' ≤ Submodule.comap φ V₁.dualAnnihilator := by
-- proof
  intro w hw
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  intro v hv
  exact h_zero v hv w hw


/--
[residue_annihilator_property](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.residue_annihilator_property := @_root_.residue_annihilator_property_path


/--
[lattice_annihilator_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma lattice_annihilator_nonneg_path
  [Field k]
  {f : ℤ →₀ k} :
-- imply
  (∀ g : ℤ →₀ k, (∀ (i : ℤ), i < 0 → g i = 0) → (∑ j ∈ f.support, f j * g (-1 - j)) = 0) → ∀ (i : ℤ), i < 0 → f i = 0 := by
-- proof
  intro hpair i hi
  specialize hpair (Finsupp.single (-1 - i) 1) (fun j hj => by
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · rfl)
  simp only [Finsupp.single_apply] at hpair
  have key : ∀ j ∈ f.support, f j * (if -1 - i = -1 - j then (1 : k) else 0) =
    if j = i then f j else 0 := by
    intro j _
    split_ifs with h1 h2
    · simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl key] at hpair
  by_cases hm : i ∈ f.support
  · rw [Finset.sum_ite_eq' f.support i] at hpair
    simp [hm] at hpair
    exact hpair
  · exact Finsupp.notMem_support_iff.mp hm


/--
[lattice_annihilator_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.lattice_annihilator_nonneg := @_root_.lattice_annihilator_nonneg_path


/--
[tate_H0_eq_intersection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma tate_H0_eq_intersection_path
  [Field k]
  {S : TateDualitySetup k} :
-- imply
  S.cechH0 = S.V₁ ⊓ S.V₂ :=
-- proof
  rfl


/--
[tate_H0_eq_intersection](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.tate_H0_eq_intersection := @_root_.tate_H0_eq_intersection_path


/--
[tate_H0_dual_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma tate_H0_dual_eq_path
  [Field k]
  {S : TateDualitySetup k} :
-- imply
  S.dual.cechH0 = (S.V₁ ⊔ S.V₂).dualAnnihilator :=
-- proof
  dual_H0_eq_annihilator_sup_path S


/--
[tate_H0_dual_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.tate_H0_dual_eq := @_root_.tate_H0_dual_eq_path


/--
[tate_duality_core](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma tate_duality_core_path
  [Field k]
  {S : TateDualitySetup k}
  [FiniteDimensional k S.V] :
-- imply
  Module.finrank k ↥S.dual.cechH0 = Module.finrank k S.cechH1 := by
-- proof
  unfold TateDualitySetup.cechH0 TateDualitySetup.dual TateDualitySetup.cechH1
  simp only
  rw [(Submodule.dualAnnihilator_sup_eq S.V₁ S.V₂).symm]
  have h_ann := Subspace.finrank_add_finrank_dualAnnihilator_eq (S.V₁ ⊔ S.V₂)
  have h_quot := Submodule.finrank_quotient_add_finrank (S.V₁ ⊔ S.V₂)
  apply Nat.add_right_cancel (m := Module.finrank k ↥(S.V₁ ⊔ S.V₂))
  rw [add_comm (Module.finrank k ↥(S.V₁ ⊔ S.V₂).dualAnnihilator)]
  convert h_ann.trans h_quot.symm using 2


/--
[tate_duality_core](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.tate_duality_core := @_root_.tate_duality_core_path


/--
[residue_characterization_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma residue_characterization_exact_path
  {k : Type*}
  [Field k]
  {n : ℤ}
  {a : k} :
-- imply
  SerreDualityCurves.residueMap k (Finsupp.single (n - 1) ((↑n : k) * a)) = 0 :=
-- proof
  SerreDualityCurves.residue_of_exact_zero k n a


/--
[residue_characterization_exact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.residue_characterization_exact := @_root_.residue_characterization_exact_path


/--
[residue_of_dt_over_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma residue_of_dt_over_t_path
  {k : Type*}
  [Field k] :
-- imply
  SerreDualityCurves.residueMap k (Finsupp.single (-1 : ℤ) (1 : k)) = 1 :=
-- proof
  SerreDualityCurves.residueMap_single_neg_one k 1


/--
[residue_of_dt_over_t](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.residue_of_dt_over_t := @_root_.residue_of_dt_over_t_path


/--
[residue_pairing_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma residue_pairing_shift_path
  {k : Type*}
  [Field k]
  {i : ℤ}
  {a : k}
  {g : ℤ →₀ k} :
-- imply
  SerreDualityCurves.residuePairing k (Finsupp.single i a) g = a * g (SerreDualityP1.residueShift i) :=
-- proof
  SerreDualityCurves.residuePairing_via_shift k i a g


/--
[residue_pairing_shift](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.residue_pairing_shift := @_root_.residue_pairing_shift_path


/--
[serre_duality_from_tate_both](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma serre_duality_from_tate_both_path
  {k : Type*}
  [Field k]
  [Field k]
  {S : TateDualitySetup k}
  [FiniteDimensional k S.V]
  {C : SmoothCompleteCurve}
  {d : ℤ}
-- given
  (h0_E h1_E h0_EK h1_EK : ℤ)
  (hRR_E : h0_E - h1_E = C.χ (1, d))
  (hRR_EK : h0_EK - h1_EK = C.χ (1, C.degK - d))
  (h_h0_EK : h0_EK = ↑(Module.finrank k ↥S.dual.cechH0))
  (h_h1_E : h1_E = ↑(Module.finrank k S.cechH1)) :
-- imply
  h0_EK = h1_E ∧ h0_E = h1_EK := by
-- proof
  have h_tate := tate_duality_core_path S
  have h_tate_int : (Module.finrank k ↥S.dual.cechH0 : ℤ) =
    (Module.finrank k S.cechH1 : ℤ) := by exact_mod_cast h_tate
  have h_first : h0_EK = h1_E := by
    rw [h_h0_EK, h_h1_E, h_tate_int]
  have hchi := SerreDualityCurves.serre_duality_chi_rank1 C d
  exact ⟨h_first, by linarith⟩


/--
[serre_duality_from_tate_both](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.serre_duality_from_tate_both := @_root_.serre_duality_from_tate_both_path


/--
[euler_char_dual_pair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma euler_char_dual_pair_path
  {k : Type*}
  [Field k]
  {C : SmoothCompleteCurve}
  {d : ℤ} :
-- imply
  C.χ (1, d) + C.χ (1, C.degK - d) = 0 :=
-- proof
  SerreDualityCurves.serre_duality_chi_rank1 C d


/--
[euler_char_dual_pair](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.euler_char_dual_pair := @_root_.euler_char_dual_pair_path


/--
[euler_char_dual_pair_rank_r](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma euler_char_dual_pair_rank_r_path
  {k : Type*}
  [Field k]
  {C : SmoothCompleteCurve}
  {r d : ℤ} :
-- imply
  C.χ (r, d) + C.χ (r, r * C.degK - d) = 0 :=
-- proof
  SerreDualityCurves.serre_duality_chi_rank_r C r d


/--
[euler_char_dual_pair_rank_r](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.euler_char_dual_pair_rank_r := @_root_.euler_char_dual_pair_rank_r_path


/--
[cechSetup_P1_H0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma cechSetup_P1_H0_path
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  (cechSetup_P1 k n).cechH0 = CohomologyP1.NonNeg k ⊓ CohomologyP1.AtMost k n :=
-- proof
  rfl


/--
[cechSetup_P1_H0](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.cechSetup_P1_H0 := @_root_.cechSetup_P1_H0_path


/--
[serre_duality_P1_from_tate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma serre_duality_P1_from_tate_path
  {k : Type}
  [Field k]
  {n : ℤ}
-- given
  (hn : n < -1) :
-- imply
  Nonempty (((ℤ →₀ k) ⧸ (CohomologyP1.NonNeg k ⊔ CohomologyP1.AtMost k n)) ≃ₗ[k] ↥(CechH0 k (-2 - n))) :=
-- proof
  ⟨SerreDualityP1.serre_duality_P1 k n hn⟩


/--
[serre_duality_P1_from_tate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.serre_duality_P1_from_tate := @_root_.serre_duality_P1_from_tate_path


/--
[serre_duality_P1_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma serre_duality_P1_dim_path
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  RiemannRoch.dimH1 k n = RiemannRoch.dimH0 k (-2 - n) :=
-- proof
  RiemannRoch.serre_duality_P1 k n


/--
[serre_duality_P1_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.serre_duality_P1_dim := @_root_.serre_duality_P1_dim_path


/--
[sum_of_residues_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma sum_of_residues_zero_path
  {k : Type*}
  [Field k]
  {n : ℕ}
  {c : Fin n → k}
  {a : Fin n → k}
-- given
  (hdist : Function.Injective a) :
-- imply
  (∑ i, ResidueSum.residuePartialFrac c a i) + ResidueSum.residueAtInfPartialFrac c a = 0 :=
-- proof
  ResidueSum.residue_sum_partial_frac c a hdist


/--
[sum_of_residues_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.sum_of_residues_zero := @_root_.sum_of_residues_zero_path


/--
[residue_implies_annihilator_inclusion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma residue_implies_annihilator_inclusion_path
  {k : Type*}
  [Field k]
  {S : TateDualitySetup k}
  {V₁' : Submodule k (Module.Dual k S.V)}
-- given
  (h_residue : ∀ f ∈ S.V₁, ∀ φ ∈ V₁', φ f = 0) :
-- imply
  V₁' ≤ S.V₁.dualAnnihilator := by
-- proof
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator]
  exact fun v hv => h_residue v hv φ hφ


/--
[residue_implies_annihilator_inclusion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.residue_implies_annihilator_inclusion := @_root_.residue_implies_annihilator_inclusion_path


/--
[annihilator_equality_gives_duality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma annihilator_equality_gives_duality_path
  {k : Type*}
  [Field k]
  {S : TateDualitySetup k}
  {V₁' : Submodule k (Module.Dual k S.V)}
  {V₂' : Submodule k (Module.Dual k S.V)}
-- given
  (h_eq : V₁' = S.V₁.dualAnnihilator)
  (h_eq₂ : V₂' = S.V₂.dualAnnihilator) :
-- imply
  V₁' ⊓ V₂' = (S.V₁ ⊔ S.V₂).dualAnnihilator := by
-- proof
  rw [h_eq, h_eq₂]
  exact (Submodule.dualAnnihilator_sup_eq S.V₁ S.V₂).symm


/--
[annihilator_equality_gives_duality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.annihilator_equality_gives_duality := @_root_.annihilator_equality_gives_duality_path


/--
[serre_duality_full](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma serre_duality_full_path
  {C : SmoothCompleteCurve}
  {d : ℤ} :
-- imply
  C.χ (1, d) + C.χ (1, C.degK - d) = 0 ∧ C.χ (1, d) = d + 1 - C.g :=
-- proof
  SerreDualityCurves.serre_duality_theorem C d


/--
[serre_duality_full](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.serre_duality_full := @_root_.serre_duality_full_path


/--
[genus_equality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma genus_equality_path
  {C : SmoothCompleteCurve} :
-- imply
  C.χ (1, 0) + C.χ (1, C.degK) = 0 :=
-- proof
  SerreDualityCurves.serre_duality_chi_O_K C


/--
[genus_equality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.genus_equality := @_root_.genus_equality_path


/--
[riemann_roch_serre](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma riemann_roch_serre_path
  {C : SmoothCompleteCurve}
  {d : ℤ}
-- given
  (h0_D h0_KD : ℤ)
  (hRR : h0_D - h0_KD = C.χ (1, d)) :
-- imply
  h0_D - h0_KD = d + 1 - C.g :=
-- proof
  SerreDualityCurves.riemann_roch_serre_form_general C d h0_D h0_KD hRR


/--
[riemann_roch_serre](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.riemann_roch_serre := @_root_.riemann_roch_serre_path


/--
[deg_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma deg_canonical_path
  {C : SmoothCompleteCurve} :
-- imply
  C.degK = 2 * C.g - 2 :=
-- proof
  SerreDualityCurves.deg_K_from_serre_duality C


/--
[deg_canonical](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.deg_canonical := @_root_.deg_canonical_path


/--
[P1_serre_duality_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma P1_serre_duality_dim_path
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  RiemannRoch.dimH1 k n = RiemannRoch.dimH0 k (-2 - n) :=
-- proof
  RiemannRoch.serre_duality_P1 k n


/--
[P1_serre_duality_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.P1_serre_duality_dim := @_root_.P1_serre_duality_dim_path


/--
[P1_riemann_roch](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma P1_riemann_roch_path
  {k : Type}
  [Field k]
  {n : ℤ} :
-- imply
  (RiemannRoch.dimH0 k n : ℤ) - (RiemannRoch.dimH1 k n : ℤ) = n + 1 :=
-- proof
  RiemannRoch.riemann_roch_P1 k n


/--
[P1_riemann_roch](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
public abbrev SerreDualityTate.P1_riemann_roch := @_root_.P1_riemann_roch_path


/--
[P1_serre_duality_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityTate.lean)
-/
@[path]
private lemma P1_serre_duality_equiv_path
  {k : Type}
  [Field k]
  {n : ℤ}
-- given
  (hn : n < -1) :
-- imply
  Module.finrank k ((ℤ →₀ k) ⧸ (CohomologyP1.NonNeg k ⊔ CohomologyP1.AtMost k n)) = Module.finrank k ↥(CechH0 k (-2 - n)) :=
-- proof
  SerreDualityP1.serre_duality_finrank k n hn


-- created on 2026-10-23
-- updated on 2026-12-30