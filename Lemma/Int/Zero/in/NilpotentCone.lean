module
public import Initialize.Tactic.Attr.Basic
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Def.v1.Atlas.LieGroups.code.NilpotentCone.Part6
public import Structure.LieAlgebra.PBWSymbolData.Type.Ring.IsDomain_ToSemiringInstRing.Function.All_ImpNeS_0.All_ImpNe_0Imp_Imp_EqMul
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Set LieAlgebra
open scoped LieAlgebra


/--
[NilpotentCone.zero_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L] :
-- imply
  (0 : L) ∈ NilpotentCone R L := by
-- proof
  simp [NilpotentCone, IsNilpotentElement, map_zero]

/--
[NilpotentCone.smul_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentCone_smul_mem
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {x : L}
  {c : R}
-- given
  (h_x : x ∈ NilpotentCone R L) :
-- imply
  c • x ∈ NilpotentCone R L := by
-- proof
  simp only [NilpotentCone, Set.mem_ofPred_eq, IsNilpotentElement] at *
  rw [map_smul]
  obtain ⟨n, hn⟩ := h_x
  exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩

/--
[NilpotentCone.mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentCone_mem_iff
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {x : L} :
-- imply
  x ∈ NilpotentCone R L ↔ IsNilpotentElement R L x :=
-- proof
  Iff.rfl

/--
[AdjointOrbit.self_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma AdjointOrbit_self_mem
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {g_act : AdjointGroupAction R L}
  {x : L} :
-- imply
  x ∈ AdjointOrbit g_act x :=
-- proof
  ⟨@One.one g_act.G g_act.instGroup.toOne, by rw [g_act.Ad_one]; rfl⟩

/--
[IsAdjointConjugate.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma IsAdjointConjugate_refl
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {g_act : AdjointGroupAction R L}
  {x : L} :
-- imply
  IsAdjointConjugate g_act x x :=
-- proof
  AdjointOrbit_self_mem (g_act := g_act) (x := x)

/--
[IsNilpotentElement.map_lieEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma IsNilpotentElement_map_lieEquiv
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {φ : L ≃ₗ⁅R⁆ L}
  {x : L}
-- given
  (h_x : IsNilpotentElement R L x) :
-- imply
  IsNilpotentElement R L (φ x) := by
-- proof
  unfold IsNilpotentElement at *
  obtain ⟨n, hn⟩ := h_x
  refine ⟨n, ?_⟩
  have key : LieAlgebra.ad R L (φ x) =
    φ.toLinearEquiv.conjRingEquiv (LieAlgebra.ad R L x) := by
    show _ = φ.toLinearEquiv.conj _
    rw [LieAlgebra.conj_ad_apply]
  rw [key, ← map_pow φ.toLinearEquiv.conjRingEquiv, hn, map_zero]

/--
[AdjointOrbit.subset_nilpotentCone](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma AdjointOrbit_subset_nilpotentCone
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  {g_act : AdjointGroupAction R L}
  {x : L}
-- given
  (h_x : IsNilpotentElement R L x) :
-- imply
  AdjointOrbit g_act x ⊆ NilpotentCone R L := by
-- proof
  intro y ⟨g, hg⟩
  rw [NilpotentCone_mem_iff, ← hg]
  exact IsNilpotentElement_map_lieEquiv (φ := g_act.Ad g) h_x

/--
[IsSl2SubmoduleOf.toLieSubmodule_toSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma IsSl2SubmoduleOf_toLieSubmodule_toSubmodule
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {t : IsSl2Triple h e f}
  {V : Submodule ℂ 𝔤}
-- given
  (h_v : IsSl2SubmoduleOf h e f V) :
-- imply
  (h_v.toLieSubmodule t).toSubmodule = V :=
-- proof
  rfl

/--
[lieSubmodule_isSl2SubmoduleOf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma lieSubmodule_isSl2SubmoduleOf
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {t : IsSl2Triple h e f}
  {W : LieSubmodule ℂ (↥(t.toLieSubalgebra ℂ)) 𝔤} :
-- imply
  IsSl2SubmoduleOf h e f W.toSubmodule := by
-- proof
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  ·
    exact W.lie_mem (x := ⟨h, IsSl2Triple.mem_toLieSubalgebra_iff.mpr
      ⟨0, 0, 1, by simp [t.lie_e_f.symm]⟩⟩) hv
  ·
    exact W.lie_mem (x := ⟨e, IsSl2Triple.mem_toLieSubalgebra_iff.mpr
      ⟨1, 0, 0, by simp⟩⟩) hv
  ·
    exact W.lie_mem (x := ⟨f, IsSl2Triple.mem_toLieSubalgebra_iff.mpr
      ⟨0, 1, 0, by simp⟩⟩) hv

/--
[IsSl2IrreducibleSubmoduleOf.toIsSl2IrreducibleLieSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma IsSl2IrreducibleSubmoduleOf_toIsSl2IrreducibleLieSubmodule
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {t : IsSl2Triple h e f}
  {V : Submodule ℂ 𝔤}
-- given
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V) :
-- imply
  IsSl2IrreducibleLieSubmodule t (h_irr.2.1.toLieSubmodule t) := by
-- proof
  constructor
  ·
    intro habs
    apply h_irr.1
    have hcoe : (h_irr.2.1.toLieSubmodule t).toSubmodule = V :=
      IsSl2SubmoduleOf_toLieSubmodule_toSubmodule h_irr.2.1
    rw [habs] at hcoe
    simpa using hcoe.symm
  ·
    intro W hW
    have hW_inv : IsSl2SubmoduleOf h e f W.toSubmodule :=
      lieSubmodule_isSl2SubmoduleOf (t := t) (W := W)
    have hcoe : (h_irr.2.1.toLieSubmodule t).toSubmodule = V :=
      IsSl2SubmoduleOf_toLieSubmodule_toSubmodule h_irr.2.1
    have hWV : W.toSubmodule ≤ V := by
      rwa [hcoe] at hW
    obtain h_bot | h_eq := h_irr.2.2 W.toSubmodule hWV hW_inv
    ·
      left
      apply LieSubmodule.toSubmodule_injective
      simpa using h_bot
    ·
      right
      apply LieSubmodule.toSubmodule_injective
      exact h_eq.trans hcoe.symm

/--
[nsmul_two_eq_zero_of_complex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma nsmul_two_eq_zero_of_complex
  [AddCommGroup M]
  [Module ℂ M]
  {x : M}
-- given
  (h : (2 : ℕ) • x = 0) :
-- imply
  x = 0 := by
-- proof
  rw [← Nat.cast_smul_eq_nsmul ℂ 2 x] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/--
[sl2_acts_trivially_on_one_dim_subspace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma sl2_acts_trivially_on_one_dim_subspace
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f v : 𝔤}
  {c_e c_f : ℂ}
-- given
  (h_t : IsSl2Triple h e f)
  (h_ev : ⁅e, v⁆ = c_e • v)
  (h_fv : ⁅f, v⁆ = c_f • v) :
-- imply
  ⁅e, v⁆ = 0 ∧ ⁅f, v⁆ = 0 ∧ ⁅h, v⁆ = 0 := by
-- proof
  have hh_v : ⁅h, v⁆ = 0 := by
    rw [show h = ⁅e, f⁆ from h_t.lie_e_f.symm]
    have h_cancel : ⁅⁅e, f⁆, v⁆ + ⁅f, ⁅e, v⁆⁆ =
        (⁅e, ⁅f, v⁆⁆ - ⁅f, ⁅e, v⁆⁆) + ⁅f, ⁅e, v⁆⁆ := by
      rw [sub_add_cancel, ← (leibniz_lie e f v).symm]
    have key : ⁅⁅e, f⁆, v⁆ = ⁅e, ⁅f, v⁆⁆ - ⁅f, ⁅e, v⁆⁆ :=
      add_right_cancel_iff.mp h_cancel
    rw [key, h_fv, h_ev, lie_smul, lie_smul, h_ev, h_fv, smul_smul, smul_smul,
      mul_comm c_f c_e, sub_self]
  have he_zero : ⁅e, v⁆ = 0 := by
    have leib := leibniz_lie h e v
    rw [h_t.lie_h_e_nsmul, nsmul_lie, hh_v, lie_zero, add_zero] at leib
    have lhs : ⁅h, ⁅e, v⁆⁆ = 0 := by rw [h_ev, lie_smul, hh_v, smul_zero]
    rw [lhs] at leib
    exact nsmul_two_eq_zero_of_complex leib.symm
  refine ⟨he_zero, ?_, hh_v⟩
  have leib := leibniz_lie h f v
  rw [h_t.lie_h_f_nsmul, neg_lie, nsmul_lie, hh_v, lie_zero, add_zero] at leib
  have lhs : ⁅h, ⁅f, v⁆⁆ = 0 := by rw [h_fv, lie_smul, hh_v, smul_zero]
  rw [lhs] at leib
  exact nsmul_two_eq_zero_of_complex (neg_eq_zero.mp leib.symm)

/--
[principal_sl2_no_centralizer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma principal_sl2_no_centralizer
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f v : 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_v : v ≠ 0)
  (h_h : ⁅h, v⁆ = 0)
  (h_e : ⁅e, v⁆ = 0)
  (h_f : ⁅f, v⁆ = 0) :
-- imply
  False := by
-- proof
  have h_f' := h_f
  clear h_f'
  apply h_v
  refine h_princ.rootData.no_joint_centralizer v ?_ ?_
  ·
    have := h_princ.h_eq_two_rho
    rw [this, smul_lie] at h_h
    exact smul_eq_zero.mp h_h |>.resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  ·
    simpa [← h_princ.e_eq_sum] using h_e

/--
[sl2_irreducible_submodule_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma sl2_irreducible_submodule_dim
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V) :
-- imply
  ∃ n : ℕ, n ≥ 1 ∧ Module.finrank ℂ V = n + 1 := by
-- proof
  have hne : V ≠ ⊥ := h_irr.1
  have hge1 : 1 ≤ Module.finrank ℂ ↥V :=
    Submodule.one_le_finrank_iff.mpr hne
  have hne1 : Module.finrank ℂ ↥V ≠ 1 := by
    intro h1
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hspan : ∀ w ∈ V, ∃ c : ℂ, w = c • v := by
      intro w hw
      have hv_ne' : (⟨v, hv_mem⟩ : ↥V) ≠ 0 := by
        simp [Submodule.mk_eq_zero]; exact hv_ne
      have hspan_top : ℂ ∙ (⟨v, hv_mem⟩ : ↥V) = ⊤ :=
        (finrank_eq_one_iff_of_nonzero ⟨v, hv_mem⟩ hv_ne').mp h1
      have hw' : (⟨w, hw⟩ : ↥V) ∈ ℂ ∙ (⟨v, hv_mem⟩ : ↥V) := by
        simp [hspan_top]
      rw [Submodule.mem_span_singleton] at hw'
      obtain ⟨c, hc⟩ := hw'
      exact ⟨c, by have := congr_arg Subtype.val hc; simp at this; exact this.symm⟩
    have he_inv := h_irr.2.1.2.1 v hv_mem
    have hf_inv := h_irr.2.1.2.2 v hv_mem
    obtain ⟨c_e, hce⟩ := hspan _ he_inv
    obtain ⟨c_f, hcf⟩ := hspan _ hf_inv
    have ⟨he0, hf0, hh0⟩ := sl2_acts_trivially_on_one_dim_subspace
      h_princ.toIsSl2Triple hce hcf
    exact principal_sl2_no_centralizer h_princ hv_ne hh0 he0 hf0
  refine ⟨Module.finrank ℂ ↥V - 1, ?_, ?_⟩
  · omega
  · omega

/--
[sl2_integration_minus_one_acts_trivially](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma sl2_integration_minus_one_acts_trivially
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V) :
-- imply
  ∀ n : ℕ, Module.finrank ℂ V = n + 1 → (-1 : ℤ) ^ n = 1 := by
-- proof
  intro n hn
  have hodd := h_princ.rootData.halfSumPosCoroots_odd_dim_irreducibles
    h_princ.h_eq_two_rho h_princ.e_eq_sum h_irr
  rw [hn] at hodd
  exact (Classical.byContradiction fun h_not_even =>
    hodd (Nat.even_add_one.mpr h_not_even)).neg_one_pow

/--
[principal_sl2_even_weights](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma principal_sl2_even_weights
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
  {n : ℕ}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V)
  (h_n : Module.finrank ℂ V = n + 1) :
-- imply
  Even n := by
-- proof
  have h_neg_one := sl2_integration_minus_one_acts_trivially h_princ h_irr n h_n
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  have : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow hne
  linarith

/--
[principal_sl2_highest_weight_even](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma principal_sl2_highest_weight_even
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V) :
-- imply
  ∀ n : ℕ, Module.finrank ℂ V = n + 1 → Even n := by
-- proof
  intro n hn
  have h_neg_one := sl2_integration_minus_one_acts_trivially h_princ h_irr n hn
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  have : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow hne
  linarith

/--
[h_eigenvalues_are_even](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma h_eigenvalues_are_even
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V) :
-- imply
  ∃ m : ℕ, m > 0 ∧ Module.finrank ℂ V = 2 * m + 1 := by
-- proof
  obtain ⟨n, hn_pos, hn_dim⟩ := sl2_irreducible_submodule_dim h_princ h_irr
  have hn_even := principal_sl2_highest_weight_even h_princ h_irr n hn_dim
  obtain ⟨m, hm⟩ := hn_even
  exact ⟨m, by omega, by omega⟩

/--
[lieCentralizer_smul_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma lieCentralizer_smul_eq
  [Field K]
  [LieRing L]
  [LieAlgebra K L]
  {c : K}
  {x : L}
-- given
  (h_c : c ≠ 0) :
-- imply
  lieCentralizer K L (c • x) = lieCentralizer K L x := by
-- proof
  ext y
  simp only [lieCentralizer, LinearMap.mem_ker]
  constructor
  ·
    intro h
    have : (LieAlgebra.ad K L (c • x)) y = c • (LieAlgebra.ad K L x) y := by
      simp [LieAlgebra.ad_apply]
    rw [this] at h
    exact (smul_eq_zero.mp h).resolve_left h_c
  ·
    intro h
    have : (LieAlgebra.ad K L (c • x)) y = c • (LieAlgebra.ad K L x) y := by
      simp [LieAlgebra.ad_apply]
    rw [this, h, smul_zero]

/--
[principal_sl2_h_is_regular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma principal_sl2_h_is_regular
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f) :
-- imply
  Module.finrank ℂ (lieCentralizer ℂ 𝔤 h) = LieAlgebra.rank ℂ 𝔤 := by
-- proof
  have h_reg := h_princ.rootData.halfSumPosCoroots_regular
  rwa [h_princ.h_eq_two_rho,
    lieCentralizer_smul_eq (by norm_num : (2 : ℂ) ≠ 0)]

/--
[finrank_ker_of_invariant_direct_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma finrank_ker_of_invariant_direct_sum
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {n : ℕ}
  {V : Fin n → Submodule ℂ 𝔤}
  {φ : 𝔤 →ₗ[ℂ] 𝔤}
-- given
  (h_int : DirectSum.IsInternal V)
  (h_inv : ∀ (i : Fin n) (v : 𝔤), v ∈ V[i] → φ v ∈ V[i]) :
-- imply
  Module.finrank ℂ (LinearMap.ker φ) = ∑ i : Fin n, Module.finrank ℂ ↥(V[i] ⊓ LinearMap.ker φ) := by
-- proof
  have sum_eq_zero_of_indep : ∀ {V' : Fin n → Submodule ℂ 𝔤},
    iSupIndep V' → ∀ {f : Fin n → 𝔤},
      (∀ i : Fin n, f[i] ∈ V'[i]) → (∑ i : Fin n, f[i]) = 0 →
      ∀ i : Fin n, f[i] = 0 := by
    intro V' hindep f hf hsum i
    have h_add : f[i] + ∑ j ∈ Finset.univ.erase i, f[j] = ∑ j : Fin n, f[j] :=
      Finset.add_sum_erase Finset.univ (fun k => f[k]) (Finset.mem_univ i)
    have heq : f[i] = -∑ j ∈ Finset.univ.erase i, f[j] :=
      eq_neg_of_add_eq_zero_left (h_add.trans hsum)
    have h2 : f[i] ∈ ⨆ (j : Fin n), ⨆ (_ : j ≠ i), V'[j] := by
      rw [heq]; apply Submodule.neg_mem; apply Submodule.sum_mem
      intro j hj; rw [Finset.mem_erase] at hj
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj.1 (hf j))
    have hdisj := hindep i; rw [disjoint_iff] at hdisj
    exact (Submodule.mem_bot (R := ℂ)).mp (hdisj ▸ Submodule.mem_inf.mpr ⟨hf i, h2⟩)
  obtain ⟨hindep, hspan⟩ :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mp h_int
  set W : Fin n → Submodule ℂ ↥(LinearMap.ker φ) :=
    fun i => V[i].comap (LinearMap.ker φ).subtype
  have hintW : DirectSum.IsInternal W := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ·
      rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]
      intro x hx1 hx2
      have hxi : ((LinearMap.ker φ).subtype x : 𝔤) ∈ V[i] := hx1
      have hxs : ((LinearMap.ker φ).subtype x : 𝔤) ∈ ⨆ j, ⨆ (_ : j ≠ i), V[j] := by
        have hmem : (LinearMap.ker φ).subtype x ∈ Submodule.map (LinearMap.ker φ).subtype
          (⨆ j, ⨆ (_ : j ≠ i), V[j].comap (LinearMap.ker φ).subtype) :=
          ⟨x, hx2, rfl⟩
        rw [Submodule.map_iSup] at hmem; simp only [Submodule.map_iSup] at hmem
        exact (iSup_mono fun j => iSup_mono fun hj =>
          Submodule.map_comap_le (LinearMap.ker φ).subtype V[j]) hmem
      rw [iSupIndep_def] at hindep; have hdisj := hindep i
      rw [Submodule.disjoint_def] at hdisj
      exact Subtype.val_injective (hdisj _ hxi hxs)
    ·
      rw [Submodule.eq_top_iff']; intro x
      have hx_top : (x : 𝔤) ∈ (⊤ : Submodule ℂ 𝔤) := Submodule.mem_top
      rw [← hspan] at hx_top
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_top
      obtain ⟨f_supp, hf_mem, hf_sum⟩ := hx_top
      have hf_sum' : ∑ i : Fin n, (f_supp i : 𝔤) = (x : 𝔤) := by
        rw [← hf_sum, Finsupp.sum]
        exact (Finset.sum_subset f_supp.support.subset_univ
          (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm
      have hxker : φ (x : 𝔤) = 0 := x.2
      have hf_sum0 : ∑ i : Fin n, φ (f_supp i : 𝔤) = 0 := by
        rwa [← map_sum, hf_sum']
      have hf_ker : ∀ i : Fin n, f_supp i ∈ LinearMap.ker φ := by
        intro i; rw [LinearMap.mem_ker]
        exact sum_eq_zero_of_indep (f := fun j => φ (f_supp j)) hindep
          (fun j => h_inv j (f_supp j) (hf_mem j)) hf_sum0 i
      have hx_eq : x = ∑ i : Fin n, (⟨f_supp i, hf_ker i⟩ : ↥(LinearMap.ker φ)) := by
        apply Subtype.ext
        simpa using hf_sum'.symm
      rw [hx_eq]
      apply Submodule.sum_mem
      intro i _
      exact Submodule.mem_iSup_of_mem i
        (show (⟨f_supp i, hf_ker i⟩ : ↥(LinearMap.ker φ)) ∈ W[i] from hf_mem i)
  have hfr : Module.finrank ℂ ↥(LinearMap.ker φ) =
      ∑ i : Fin n, Module.finrank ℂ ↥W[i] := by
    set b := fun i : Fin n => Module.finBasis ℂ ↥W[i]
    rw [Module.finrank_eq_card_basis (hintW.collectedBasis b)]
    simp [Fintype.card_sigma]
  rw [hfr]
  congr 1; ext i
  change Module.finrank ℂ ↥(Submodule.comap (LinearMap.ker φ).subtype V[i]) = _
  rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker φ) _, Submodule.map_comap_subtype,
    inf_comm]

/--
[sl2_raising_kernel_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma sl2_raising_kernel_nonempty
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {V : Submodule ℂ 𝔤}
-- given
  (h_irr : IsSl2IrreducibleSubmoduleOf h e f V)
  (h_e : IsNilpotentElement ℂ 𝔤 e) :
-- imply
  V ⊓ LinearMap.ker (LieAlgebra.ad ℂ 𝔤 e) ≠ ⊥ := by
-- proof
  have hV_ne_bot : V ≠ ⊥ := h_irr.1
  have hV_inv : ∀ v ∈ V, (LieAlgebra.ad ℂ 𝔤 e) v ∈ V := h_irr.2.1.2.1
  have hV_nt : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV_ne_bot
  have hnil : IsNilpotent ((LieAlgebra.ad ℂ 𝔤 e : 𝔤 →ₗ[ℂ] 𝔤).restrict hV_inv) := by
    obtain ⟨n, hn⟩ := h_e
    exact ⟨n, by rw [Module.End.pow_restrict]; ext ⟨v, hv⟩; simp [hn]⟩
  have hker : ((LieAlgebra.ad ℂ 𝔤 e : 𝔤 →ₗ[ℂ] 𝔤).restrict hV_inv).ker ≠ ⊥ := by
    intro habs
    rw [LinearMap.ker_eq_bot] at habs
    obtain ⟨n, hn⟩ := hnil
    have hinj : ∀ k, Function.Injective
      (⇑((LieAlgebra.ad ℂ 𝔤 e : 𝔤 →ₗ[ℂ] 𝔤).restrict hV_inv ^ k) : V → V) := by
      intro k; induction k with
      | zero => intro a b h; simpa using h
      | succ k ih =>
        intro a b hab; rw [pow_succ'] at hab
        exact ih (habs hab)
    have h0 := hinj n; rw [hn] at h0
    have : Subsingleton V :=
      ⟨fun a b => by have := @h0 a b; simp at this; exact this⟩
    exact absurd hV_nt (not_nontrivial_iff_subsingleton.mpr this)
  rw [Submodule.ne_bot_iff] at hker ⊢
  obtain ⟨⟨v, hv⟩, hvmem, hvne⟩ := hker
  simp only [LinearMap.mem_ker, LinearMap.restrict_apply, Subtype.ext_iff,
    Submodule.coe_zero] at hvmem
  exact ⟨v, Submodule.mem_inf.mpr ⟨hv, LinearMap.mem_ker.mpr hvmem⟩,
    fun heq => hvne (by subst heq; rfl)⟩

/--
[ker_ad_e_ad_h_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma ker_ad_e_ad_h_invariant
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
  {t : IsSl2Triple h e f}
  {V : Submodule ℂ 𝔤}
-- given
  (h_v : IsSl2SubmoduleOf h e f V) :
-- imply
  ∀ v ∈ V ⊓ LinearMap.ker (LieAlgebra.ad ℂ 𝔤 e), (LieAlgebra.ad ℂ 𝔤 h) v ∈ V ⊓ LinearMap.ker (LieAlgebra.ad ℂ 𝔤 e) := by
-- proof
  intro v hv
  simp only [Submodule.mem_inf, LinearMap.mem_ker] at hv ⊢
  refine ⟨h_v.1 v hv.1, ?_⟩
  simp only [LieAlgebra.ad_apply]
  simp only [LieAlgebra.ad_apply] at hv
  rw [leibniz_lie e h v, hv.2, lie_zero, add_zero]
  have : ⁅e, h⁆ = -(2 • e) := by
    rw [← lie_skew]; simp [t.lie_h_e_nsmul]
  rw [this, neg_lie, nsmul_lie, hv.2, smul_zero, neg_zero]

/--
[BorelSubgroupData.levi_product](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma BorelSubgroupData_levi_product
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {r_sd : RootSystemData 𝔤}
  {b_d : BorelSubgroupData 𝔤 r_sd}
  {t : b_d.H_torus}
  {n : b_d.N_unip} :
-- imply
  ∃ b : b_d.B, ∀ x : 𝔤, (b_d.AdB b : 𝔤 → 𝔤) x = (b_d.AdB (b_d.embedH t) : 𝔤 → 𝔤) ((b_d.AdB (b_d.embedN n) : 𝔤 → 𝔤) x) := by
-- proof
  refine ⟨@HMul.hMul b_d.B b_d.B b_d.B (@instHMul b_d.B b_d.instGroupB.toMul)
    (b_d.embedH t) (b_d.embedN n), ?_⟩
  intro x
  exact congr_fun (b_d.AdB_mul (b_d.embedH t) (b_d.embedN n)) x

/--
[principal_nilpotent_borel_orbit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma principal_nilpotent_borel_orbit
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  (b_d : BorelSubgroupData 𝔤 h_princ.rootData) :
-- imply
  b_d.borelOrbit e = b_d.regularNilpotentSet := by
-- proof
  have he : e = ∑ j : Fin h_princ.rootData.rankVal,
    b_d.rootVector (b_d.simpleRootVectorBij j) := by
    conv_lhs => rw [h_princ.e_eq_sum]
    congr 1; ext j; exact (b_d.simpleRootVector_eq j).symm
  ext x
  simp only [BorelSubgroupData.borelOrbit, BorelSubgroupData.regularNilpotentSet, Set.mem_ofPred_eq]
  constructor
  ·
    rintro ⟨b, rfl⟩
    obtain ⟨t, n, hlevi⟩ := b_d.levi_decomp b
    obtain ⟨c, hc_simple, hc_eq⟩ := b_d.unip_orbit_fwd n
    have hbe : @b_d.AdB b e =
      ∑ i, (c i * (b_d.torus_scaling t i : ℂ)) • b_d.rootVector i := by
      have h1 : @b_d.AdB b e = (b_d.AdB (b_d.embedH t))
        ((b_d.AdB (b_d.embedN n)) e) := hlevi e
      have hN : (b_d.AdB (b_d.embedN n) : 𝔤 → 𝔤) e =
          (b_d.AdB (b_d.embedN n) : 𝔤 → 𝔤)
            (∑ j, b_d.rootVector (b_d.simpleRootVectorBij j)) := by
        rw [← he]
      rw [h1, hN, hc_eq, map_sum]
      simp only [map_smul]
      congr 1; ext i; rw [b_d.torus_action_eq, smul_smul]
    refine ⟨fun i => c i * (b_d.torus_scaling t i : ℂ), fun i hi => ?_, ?_⟩
    · exact mul_ne_zero (hc_simple i hi ▸ one_ne_zero) (Units.ne_zero _)
    · exact hbe
  ·
    rintro ⟨c, hc_nz, rfl⟩
    have hc_units : ∀ j : Fin h_princ.rootData.rankVal,
      c (b_d.simpleRootVectorBij j) ≠ 0 :=
      fun j => hc_nz _ (b_d.simpleRootVectorBij_isSimple j)
    let s : Fin h_princ.rootData.rankVal → ℂˣ :=
      fun j => Units.mk0 (c (b_d.simpleRootVectorBij j)) (hc_units j)
    obtain ⟨t, ht_simple⟩ := b_d.torus_simple_surj s
    let d (i : Fin b_d.numPosRoots) : ℂ := c i / (b_d.torus_scaling t i : ℂ)
    have hd_simple : ∀ i, b_d.isSimple i → d i = 1 := by
      intro i hi
      obtain ⟨j, hj⟩ := b_d.simpleRootVectorBij_surj i hi
      subst hj
      simp only [d]
      have : (b_d.torus_scaling t (b_d.simpleRootVectorBij j) : ℂ) = (s j : ℂ) := by
        congr 1; exact ht_simple j
      rw [this]
      simp [s, div_self (hc_units j)]
    obtain ⟨n, hn_eq⟩ := b_d.unip_orbit_bwd d hd_simple
    obtain ⟨b, hb_eq⟩ := BorelSubgroupData_levi_product (b_d := b_d) (t := t) (n := n)
    refine ⟨b, ?_⟩
    show @b_d.AdB b e = ∑ i, c i • b_d.rootVector i
    have h1 : @b_d.AdB b e = (b_d.AdB (b_d.embedH t))
      ((b_d.AdB (b_d.embedN n)) e) := hb_eq e
    have hN : (b_d.AdB (b_d.embedN n) : 𝔤 → 𝔤) e =
        (b_d.AdB (b_d.embedN n) : 𝔤 → 𝔤)
          (∑ j, b_d.rootVector (b_d.simpleRootVectorBij j)) := by
      rw [← he]
    rw [h1, hN, hn_eq, map_sum]
    simp only [map_smul]
    congr 1; ext i
    rw [b_d.torus_action_eq, smul_smul]
    congr 1
    exact div_mul_cancel₀ (c i) (Units.ne_zero (b_d.torus_scaling t i))

/--
[exists_regular_and_cartan_engel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma exists_regular_and_cartan_engel
  [Field K]
  [LieRing L']
  [LieAlgebra K L']
  [Module.Finite K L']
  [Infinite K] :
-- imply
  ∃ x : L', LieAlgebra.IsRegular K x ∧ (LieSubalgebra.engel K x).IsCartanSubalgebra := by
-- proof
  have h : (Module.finrank K L' : Cardinal) ≤ Cardinal.mk K :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp ‹Infinite K›)
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular_of_finrank_le_card K L' h
  refine ⟨x, hx, ?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set Ex : {LieSubalgebra.engel K z | z ∈ LieSubalgebra.engel K x} :=
    ⟨LieSubalgebra.engel K x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot Ex from @this ⟨LieSubalgebra.engel K y, y, hy, rfl⟩
  apply engel_isBot_of_isMin h (LieSubalgebra.engel K x) Ex le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank K (LieSubalgebra.engel K x) ≤
    Module.finrank K (LieSubalgebra.engel K y) by
    suffices LieSubalgebra.engel K y = LieSubalgebra.engel K x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank K x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

/--
[exists_cartan_finrank_eq_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma exists_cartan_finrank_eq_rank
  [Field K]
  [LieRing L']
  [LieAlgebra K L']
  [Module.Finite K L']
  [Infinite K] :
-- imply
  ∃ H : LieSubalgebra K L', H.IsCartanSubalgebra ∧ Module.finrank K H = LieAlgebra.rank K L' := by
-- proof
  obtain ⟨x, hx_reg, hx_cartan⟩ := exists_regular_and_cartan_engel (K := K) (L' := L')
  exact ⟨LieSubalgebra.engel K x, hx_cartan,
    (LieAlgebra.isRegular_iff_finrank_engel_eq_rank K x).mp hx_reg⟩

/--
[NilpotentCone.nonempty_of_isSemisimple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentCone_nonempty_of_isSemisimple
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Nontrivial 𝔤] :
-- imply
  (NilpotentCone ℂ 𝔤).Nonempty :=
-- proof
  ⟨0, main (R := ℂ) (L := 𝔤)⟩

/--
[adjointOrbit_isIrreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma adjointOrbit_isIrreducible
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [TopologicalSpace 𝔤]
  {g_act : AdjointGroupAction ℂ 𝔤}
  {e : 𝔤}
-- given
  (h_enil : IsNilpotentElement ℂ 𝔤 e)
  (h_ereg : IsRegularElement ℂ 𝔤 e) :
-- imply
  IsIrreducible (AdjointOrbit g_act e) := by
-- proof
  have h_enil' := h_enil
  clear h_enil'
  have h_ereg' := h_ereg
  clear h_ereg'
  have orbit_eq : AdjointOrbit g_act e = Set.range (fun g => g_act.Ad g e) := by
    ext y; simp [AdjointOrbit, Set.mem_range]
  rw [orbit_eq, ← Set.image_univ]
  let : TopologicalSpace g_act.G := g_act.instTopologicalSpaceG
  let : IrreducibleSpace g_act.G := g_act.instIrreducibleSpaceG
  exact (IrreducibleSpace.isIrreducible_univ g_act.G).image _
    (g_act.orbit_map_continuous _ e).continuousOn

/--
[NilpotentConeCoordinateRing.toGenericFiber_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentConeCoordinateRing_toGenericFiber_injective
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  {s_g0 : NilpotentConeCoordinateRing (𝔤 := 𝔤)} :
-- imply
  Function.Injective s_g0.toGenericFiber := by
-- proof
  let := s_g0.instCommRing
  let := s_g0.instGenericFiberCommRing
  let := s_g0.instCarrierGenericFiberAlg
  let := s_g0.instIsLocalization
  rw [show (s_g0.toGenericFiber : s_g0.carrier →+* s_g0.genericFiber) =
    algebraMap s_g0.carrier s_g0.genericFiber from s_g0.toGenericFiber_eq]
  exact IsLocalization.injective (M := s_g0.locSubmonoid) s_g0.genericFiber
    s_g0.locSubmonoid_le_nonZeroDivisors

/--
[NilpotentConeCoordinateRing.instIsReduced_of_structure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentConeCoordinateRing_instIsReduced_of_structure
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  {s_g0 : NilpotentConeCoordinateRing (𝔤 := 𝔤)} :
-- imply
  @IsReduced s_g0.carrier s_g0.instCommRing.toMonoidWithZero.toZero s_g0.instCommRing.toSemiring.toMonoidWithZero.toMonoid.toPow := by
-- proof
  let := s_g0.instCommRing
  let := s_g0.instGenericFiberCommRing
  constructor
  intro x ⟨n, hn⟩
  have h_nilp : IsNilpotent (s_g0.toGenericFiber x) :=
    ⟨n, by rw [← s_g0.toGenericFiber.map_pow, hn, s_g0.toGenericFiber.map_zero]⟩
  have := s_g0.instGenericFiberSemisimple
  have h_zero : s_g0.toGenericFiber x = 0 :=
    IsReduced.eq_zero (s_g0.toGenericFiber x) h_nilp
  let := s_g0.instCarrierGenericFiberAlg
  let := s_g0.instIsLocalization
  exact NilpotentConeCoordinateRing_toGenericFiber_injective (s_g0 := s_g0)
    (by rw [h_zero, s_g0.toGenericFiber.map_zero])

/--
[NilpotentConeCoordinateRing.genericFiber_isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentConeCoordinateRing_genericFiber_isReduced
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  {s_g0 : NilpotentConeCoordinateRing (𝔤 := 𝔤)} :
-- imply
  @IsReduced s_g0.genericFiber s_g0.instGenericFiberCommRing.toZero s_g0.instGenericFiberCommRing.toMonoid.toPow := by
-- proof
  let := s_g0.instGenericFiberCommRing
  have := s_g0.instGenericFiberSemisimple
  exact inferInstance

/--
[NilpotentCone.isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma NilpotentCone_isReduced
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  {s_g0 : NilpotentConeCoordinateRing (𝔤 := 𝔤)} :
-- imply
  @IsReduced s_g0.carrier s_g0.instCommRing.toMonoidWithZero.toZero
    s_g0.instCommRing.toSemiring.toMonoidWithZero.toMonoid.toPow := by
-- proof
  let := s_g0.instCommRing
  let := s_g0.instGenericFiberCommRing
  constructor
  intro x ⟨n, hn⟩
  have h_nilp : IsNilpotent (s_g0.toGenericFiber x) :=
    ⟨n, by rw [← s_g0.toGenericFiber.map_pow, hn, s_g0.toGenericFiber.map_zero]⟩
  have hred := NilpotentConeCoordinateRing_genericFiber_isReduced (s_g0 := s_g0)
  have := hred
  apply NilpotentConeCoordinateRing_toGenericFiber_injective (s_g0 := s_g0)
  rw [IsReduced.eq_zero (s_g0.toGenericFiber x) h_nilp, s_g0.toGenericFiber.map_zero]

/--
[nontrivial_of_hasDomainAssociatedGraded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma nontrivial_of_hasDomainAssociatedGraded
  [Ring R]
-- given
  (h : HasDomainAssociatedGraded R) :
-- imply
  Nontrivial R := by
-- proof
  obtain ⟨v, hv0, hv1, -, -⟩ := h
  exact ⟨⟨0, 1, fun h01 => hv1 (by rw [← h01, hv0])⟩⟩

/--
[isDomain_of_hasDomainAssociatedGraded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma isDomain_of_hasDomainAssociatedGraded
  [Ring R]
-- given
  (h : HasDomainAssociatedGraded R) :
-- imply
  IsDomain R := by
-- proof
  have : Nontrivial R := nontrivial_of_hasDomainAssociatedGraded (R := R) h
  obtain ⟨v, hv0, _, hvne, hvmul⟩ := h
  have hNoZero : NoZeroDivisors R := by
    constructor
    intro a b hab
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    have h1 := hvmul a b ha hb
    rw [hab, hv0] at h1
    have h1' : v a + v b = ⊥ := h1.symm
    rw [WithBot.add_eq_bot] at h1'
    exact h1'.elim (hvne a ha) (hvne b hb)
  exact NoZeroDivisors.to_isDomain R

/--
[hasDomainAssociatedGraded_of_subMulFiltrationDomain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma hasDomainAssociatedGraded_of_subMulFiltrationDomain
  [Ring R]
  {w : SubMulFiltrationDomain R} :
-- imply
  HasDomainAssociatedGraded R :=
-- proof
  ⟨w.v, w.v_zero, w.v_one, w.v_nonzero, fun a b ha hb =>
    le_antisymm (not_lt.mp (w.gr_domain a b ha hb)) (w.v_submul a b ha hb)⟩

/--
[no_cancellation_of_pbwSymbolData](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
@[path]
private lemma no_cancellation_of_pbwSymbolData
  [Ring R]
  {v : R → WithBot ℤ}
  {d_data : PBWSymbolData v} :
-- imply
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ¬(v a + v b < v (a * b)) := by
-- proof
  intro a b ha hb hlt
  have h := d_data.σ_cancel a b ha hb hlt
  let := d_data.instRing
  have := d_data.instDomain
  obtain h | h := mul_eq_zero.mp h
  · exact d_data.σ_nonzero a ha h
  · exact d_data.σ_nonzero b hb h


/--
[NilpotentCone.zero_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentCone.zero_mem := @_root_.main

/--
[NilpotentCone.smul_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentCone.smul_mem := @_root_.NilpotentCone_smul_mem

/--
[NilpotentCone.mem_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentCone.mem_iff := @_root_.NilpotentCone_mem_iff

/--
[AdjointOrbit.self_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.AdjointOrbit.self_mem := @_root_.AdjointOrbit_self_mem

/--
[IsAdjointConjugate.refl](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.IsAdjointConjugate.refl := @_root_.IsAdjointConjugate_refl

/--
[IsNilpotentElement.map_lieEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.IsNilpotentElement.map_lieEquiv := @_root_.IsNilpotentElement_map_lieEquiv

/--
[AdjointOrbit.subset_nilpotentCone](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.AdjointOrbit.subset_nilpotentCone := @_root_.AdjointOrbit_subset_nilpotentCone

/--
[IsSl2SubmoduleOf.toLieSubmodule_toSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.IsSl2SubmoduleOf.toLieSubmodule_toSubmodule := @_root_.IsSl2SubmoduleOf_toLieSubmodule_toSubmodule

/--
[lieSubmodule_isSl2SubmoduleOf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.lieSubmodule_isSl2SubmoduleOf := @_root_.lieSubmodule_isSl2SubmoduleOf

/--
[IsSl2IrreducibleSubmoduleOf.toIsSl2IrreducibleLieSubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.IsSl2IrreducibleSubmoduleOf.toIsSl2IrreducibleLieSubmodule := @_root_.IsSl2IrreducibleSubmoduleOf_toIsSl2IrreducibleLieSubmodule

/--
[nsmul_two_eq_zero_of_complex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.nsmul_two_eq_zero_of_complex := @_root_.nsmul_two_eq_zero_of_complex

/--
[sl2_acts_trivially_on_one_dim_subspace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.sl2_acts_trivially_on_one_dim_subspace := @_root_.sl2_acts_trivially_on_one_dim_subspace

/--
[principal_sl2_no_centralizer](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.principal_sl2_no_centralizer := @_root_.principal_sl2_no_centralizer

/--
[sl2_irreducible_submodule_dim](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.sl2_irreducible_submodule_dim := @_root_.sl2_irreducible_submodule_dim

/--
[sl2_integration_minus_one_acts_trivially](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.sl2_integration_minus_one_acts_trivially := @_root_.sl2_integration_minus_one_acts_trivially

/--
[principal_sl2_even_weights](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.principal_sl2_even_weights := @_root_.principal_sl2_even_weights

/--
[principal_sl2_highest_weight_even](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.principal_sl2_highest_weight_even := @_root_.principal_sl2_highest_weight_even

/--
[h_eigenvalues_are_even](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.h_eigenvalues_are_even := @_root_.h_eigenvalues_are_even

/--
[lieCentralizer_smul_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.lieCentralizer_smul_eq := @_root_.lieCentralizer_smul_eq

/--
[principal_sl2_h_is_regular](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.principal_sl2_h_is_regular := @_root_.principal_sl2_h_is_regular

/--
[finrank_ker_of_invariant_direct_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.finrank_ker_of_invariant_direct_sum := @_root_.finrank_ker_of_invariant_direct_sum

/--
[sl2_raising_kernel_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.sl2_raising_kernel_nonempty := @_root_.sl2_raising_kernel_nonempty

/--
[ker_ad_e_ad_h_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.ker_ad_e_ad_h_invariant := @_root_.ker_ad_e_ad_h_invariant

/--
[BorelSubgroupData.levi_product](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.BorelSubgroupData.levi_product := @_root_.BorelSubgroupData_levi_product

/--
[principal_nilpotent_borel_orbit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.principal_nilpotent_borel_orbit
  {𝔤 : Type*}
  [LieRing 𝔤]
  [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤]
  [Module.Free ℂ 𝔤]
  {h e f : 𝔤}
-- given
  (h_princ : IsPrincipalSl2Triple h e f)
  {b_d : BorelSubgroupData 𝔤 h_princ.rootData} :
-- imply
  b_d.borelOrbit e = b_d.regularNilpotentSet :=
-- proof
  _root_.principal_nilpotent_borel_orbit h_princ b_d

/--
[exists_regular_and_cartan_engel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.exists_regular_and_cartan_engel := @_root_.exists_regular_and_cartan_engel

/--
[exists_cartan_finrank_eq_rank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.exists_cartan_finrank_eq_rank := @_root_.exists_cartan_finrank_eq_rank

/--
[NilpotentCone.nonempty_of_isSemisimple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentCone.nonempty_of_isSemisimple := @_root_.NilpotentCone_nonempty_of_isSemisimple

/--
[adjointOrbit_isIrreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.adjointOrbit_isIrreducible := @_root_.adjointOrbit_isIrreducible

/--
[NilpotentConeCoordinateRing.toGenericFiber_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentConeCoordinateRing.toGenericFiber_injective := @_root_.NilpotentConeCoordinateRing_toGenericFiber_injective

/--
[NilpotentConeCoordinateRing.instIsReduced_of_structure](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentConeCoordinateRing.instIsReduced_of_structure := @_root_.NilpotentConeCoordinateRing_instIsReduced_of_structure

/--
[NilpotentConeCoordinateRing.genericFiber_isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentConeCoordinateRing.genericFiber_isReduced := @_root_.NilpotentConeCoordinateRing_genericFiber_isReduced

/--
[NilpotentCone.isReduced](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.NilpotentCone.isReduced := @_root_.NilpotentCone_isReduced

/--
[nontrivial_of_hasDomainAssociatedGraded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.nontrivial_of_hasDomainAssociatedGraded := @_root_.nontrivial_of_hasDomainAssociatedGraded

/--
[isDomain_of_hasDomainAssociatedGraded](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.isDomain_of_hasDomainAssociatedGraded := @_root_.isDomain_of_hasDomainAssociatedGraded

/--
[hasDomainAssociatedGraded_of_subMulFiltrationDomain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.hasDomainAssociatedGraded_of_subMulFiltrationDomain := @_root_.hasDomainAssociatedGraded_of_subMulFiltrationDomain

/--
[no_cancellation_of_pbwSymbolData](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean)
-/
public abbrev LieAlgebra.no_cancellation_of_pbwSymbolData := @_root_.no_cancellation_of_pbwSymbolData


-- created on 2026-10-23
-- updated on 2026-12-25
