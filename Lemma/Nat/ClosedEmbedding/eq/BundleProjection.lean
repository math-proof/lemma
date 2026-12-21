module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.LieGroups.code.BorelWeil.Part6
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
attribute [instance] CoadjointOrbitData.instGroup


/--
[SpringerResolutionData.closedEmbedding_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma main
  {D : SpringerResolutionData}
  {y : D.CotangentBundle} :
-- imply
  D.closedEmbedding y = (D.bundleProjection y, D.springerMap y) :=
-- proof
  rfl

/--
[SpringerResolutionData.closedEmbedding_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma closedEmbedding_injective_path
  {D : SpringerResolutionData} :
-- imply
  Function.Injective D.closedEmbedding := by
-- proof
  intro y₁ y₂ h
  simp only [SpringerResolutionData.closedEmbedding, Prod.mk.injEq] at h
  exact D.cotangentBundle_ext y₁ y₂ h.1 h.2

/--
[kirillovKostant_kernel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma kirillovKostant_kernel_path
  [CommRing k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
-- given
  (f : 𝔤 →ₗ[k] k)
  (x : 𝔤) :
-- imply
  (∀ y : 𝔤, (kirillovKostantForm k 𝔤 f).bilin x y = 0) ↔ x ∈ coadjointStabilizer k 𝔤 f :=
-- proof
  Iff.rfl

/--
[kirillovKostant_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma kirillovKostant_closed_path
  [CommRing k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
-- given
  (f : 𝔤 →ₗ[k] k)
  (x y z : 𝔤) :
-- imply
  f (Bracket.bracket y (Bracket.bracket x z)) + f (Bracket.bracket z (Bracket.bracket y x)) + f (Bracket.bracket x (Bracket.bracket z y)) = 0 := by
-- proof
  have jacobi := lie_jacobi x z y
  have h := congr_arg f jacobi
  simp only [map_add, map_zero] at h
  set a := f (Bracket.bracket x (Bracket.bracket z y))
  set b := f (Bracket.bracket z (Bracket.bracket y x))
  set c := f (Bracket.bracket y (Bracket.bracket x z))
  calc
    _ = a + b + c := by ring
    _ = 0 := h

/--
[CoadjointOrbitData.mem_orbit_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma mem_orbit_iff_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {d : CoadjointOrbitData k' 𝔤'}
  {f ξ : 𝔤' →ₗ[k'] k'} :
-- imply
  ξ ∈ d.orbit f ↔ ∃ g : d.G, d.coadjointAction g f = ξ := by
-- proof
  simp [CoadjointOrbitData.orbit, Set.mem_range]

/--
[CoadjointOrbitData.Ad_inv_cancel_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma ad_inv_cancel_left_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {d : CoadjointOrbitData k' 𝔤'}
-- given
  (g : d.G)
  (x : 𝔤') :
-- imply
  (d.Ad g⁻¹) ((d.Ad g) x) = x := by
-- proof
  have h : d.Ad g⁻¹ * d.Ad g = 1 := by
    rw [← d.Ad.map_mul, inv_mul_cancel, d.Ad.map_one]
  calc
    _ = (d.Ad g⁻¹ * d.Ad g) x := (LinearEquiv.mul_apply _ _ _).symm
    _ = (1 : 𝔤' ≃ₗ[k'] 𝔤') x := by rw [h]
    _ = x := by simp

/--
[kirillovKostant_G_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma kirillovKostant_G_invariant_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {d : CoadjointOrbitData k' 𝔤'}
-- given
  (g : d.G)
  (f : 𝔤' →ₗ[k'] k')
  (y z : 𝔤') :
-- imply
  d.coadjointAction g f (Bracket.bracket (d.Ad g y) (d.Ad g z)) = f (Bracket.bracket y z) := by
-- proof
  rw [d.coadjoint_formula, ← d.Ad_preserves_bracket]
  congr 1
  exact ad_inv_cancel_left_path (d := d) g (Bracket.bracket y z)

/--
[kirillovKostant_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma kirillovKostant_symplectic_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {d : CoadjointOrbitData k' 𝔤'}
  {f : 𝔤' →ₗ[k'] k'} :
-- imply
  (∀ y z : 𝔤', f (Bracket.bracket y z) = - f (Bracket.bracket z y)) ∧ (∀ x : 𝔤', (∀ y : 𝔤', f (Bracket.bracket x y) = 0) ↔ x ∈ coadjointStabilizer k' 𝔤' f) ∧ (∀ (g : d.G) (y z : 𝔤'), d.coadjointAction g f (Bracket.bracket (d.Ad g y) (d.Ad g z)) = f (Bracket.bracket y z)) ∧ (∀ x y z : 𝔤', f (Bracket.bracket y (Bracket.bracket x z)) + f (Bracket.bracket z (Bracket.bracket y x)) + f (Bracket.bracket x (Bracket.bracket z y)) = 0) := by
-- proof
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro y z
    have := (kirillovKostantForm k' 𝔤' f).skew_symm y z
    simp only [kirillovKostantForm, LinearMap.coe_mk, AddHom.coe_mk] at this
    exact this
  ·
    intro x
    exact kirillovKostant_kernel_path (k := k') (𝔤 := 𝔤') f x
  ·
    intro g y z
    exact kirillovKostant_G_invariant_path (d := d) g f y z
  ·
    intro x y z
    exact kirillovKostant_closed_path (k := k') (𝔤 := 𝔤') f x y z

/--
[even_sub_even_of_lt_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma even_sub_even_of_lt_ge_two_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {m n : ℕ}
-- given
  (h_m : Even m)
  (h_n : Even n)
  (h_lt : n < m) :
-- imply
  2 ≤ m - n := by
-- proof
  obtain ⟨a, ha⟩ := h_m
  obtain ⟨b, hb⟩ := h_n
  have h_nm : n < m := h_lt
  omega

/--
[normalVariety_singular_locus_codim_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma normalVariety_singular_locus_codim_ge_two_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  [IsIntegrallyClosed R]
  {𝔭 : Ideal R} [𝔭.IsPrime]
-- given
  (h_p : 𝔭.height = 1) :
-- imply
  IsRegularLocalRing (Localization.AtPrime 𝔭) := by
-- proof
  set S := Localization.AtPrime 𝔭
  have : IsIntegrallyClosed S :=
    isIntegrallyClosed_of_isLocalization S 𝔭.primeCompl 𝔭.primeCompl_le_nonZeroDivisors
  have hdim : ringKrullDim S = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭 S]
    exact_mod_cast h_p
  have hunique : ∀ P : Ideal S, P ≠ ⊥ → P.IsPrime →
      P = IsLocalRing.maximalIdeal S := by
    intro P hP hPprime
    have := hPprime
    have hle := IsLocalRing.le_maximalIdeal (R := S) hPprime.ne_top
    by_contra hne
    have hlt : P < IsLocalRing.maximalIdeal S := lt_of_le_of_ne hle hne
    have h_bot_lt_P : (⊥ : Ideal S) < P := bot_lt_iff_ne_bot.mpr hP
    have h1 : (⊥ : Ideal S).height + 1 ≤ P.height :=
      Ideal.height_add_one_le_of_lt_of_isPrime h_bot_lt_P
    have h2 : P.height + 1 ≤ (IsLocalRing.maximalIdeal S).height :=
      Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h0 : (⊥ : Ideal S).height = 0 := by
      rw [Ideal.height_eq_zero_iff]
      rw [IsDomain.minimalPrimes_eq_singleton_bot]
      exact Set.mem_singleton _
    have hge2 : (IsLocalRing.maximalIdeal S).height ≥ 2 := calc
      _ = 0 + 1 + 1 := by norm_num
      _ ≤ P.height + 1 := by
        gcongr
        rwa [← h0]
      _ ≤ (IsLocalRing.maximalIdeal S).height := h2
    have hmaxht : (IsLocalRing.maximalIdeal S).height = 1 := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)
      rw [hdim] at this
      exact_mod_cast this
    rw [hmaxht] at hge2
    exact absurd hge2 (by norm_num)
  have hcond : IsIntegrallyClosed S ∧
      ∀ P : Ideal S, P ≠ ⊥ → P.IsPrime → P = IsLocalRing.maximalIdeal S :=
    ⟨inferInstance, hunique⟩
  have : IsPrincipalIdealRing S :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain S).out 4 1).mp hcond
  exact IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing _

/--
[ResolutionData.pStar_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma pStar_injective_path
  [Field k]
  {R : ResolutionData k} :
-- imply
  Function.Injective R.pStar := by
-- proof
  obtain ⟨φ, hφ⟩ := R.hFracIso
  intro a b hab
  have ha := hφ a
  have hb := hφ b
  rw [hab] at ha
  rw [← hb] at ha
  exact IsFractionRing.injective R.OY (FractionRing R.OY) (φ.injective ha)

/--
[resolution_pullback_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma resolution_pullback_surjective_path
  [Field k]
  {R : ResolutionData k} :
-- imply
  Function.Surjective R.pStar := by
-- proof
  let : Algebra R.OY R.OX := R.pStar.toAlgebra
  intro f
  have hf : IsIntegral R.OY f := R.hProper.isIntegral f
  obtain ⟨φ, hφ⟩ := R.hFracIso
  let ψ : R.OX →+* FractionRing R.OY :=
    φ.symm.toRingHom.comp (algebraMap R.OX (FractionRing R.OX))
  have hcomp : (algebraMap R.OY (FractionRing R.OY)).comp (RingHom.id R.OY) =
      ψ.comp (algebraMap R.OY R.OX) := by
    ext r
    simp only [RingHom.comp_apply, RingHom.id_apply, ψ, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [show algebraMap R.OY R.OX r = R.pStar r from rfl, ← hφ r]
    simp [RingEquiv.symm_apply_apply]
  have hf_integral : IsIntegral R.OY (ψ f) :=
    hf.map_of_comp_eq (RingHom.id R.OY) ψ hcomp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hf_integral
  refine ⟨y, ?_⟩
  have h1 : φ (algebraMap R.OY (FractionRing R.OY) y) =
      algebraMap R.OX (FractionRing R.OX) f := by
    rw [hy]
    simp only [ψ, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply,
      RingHom.coe_coe, RingEquiv.apply_symm_apply]
  apply IsFractionRing.injective R.OX (FractionRing R.OX)
  rw [← hφ y, h1]

/--
[resolution_pullback_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma resolution_pullback_isIso_path
  [Field k]
  {R : ResolutionData k} :
-- imply
  Function.Bijective R.pStar :=
-- proof
  ⟨pStar_injective_path (R := R), resolution_pullback_surjective_path (R := R)⟩

/--
[graded_map_reflects_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma graded_map_reflects_mem_path
  [Field k]
  [CommRing R]
  [Algebra k R]
  [CommRing S]
  [Algebra k S]
  {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k S} [GradedAlgebra ℬ]
  {f : R →ₐ[k] S}
  {n : ℕ}
  {a : R}
-- given
  (h_grade : ∀ n, ∀ a ∈ 𝒜 n, f a ∈ ℬ n)
  (h_inj : Function.Injective f)
  (h_a : f a ∈ ℬ n) :
-- imply
  a ∈ 𝒜 n := by
-- proof
  have naturality : ∀ (m : ℕ) (b : R),
      f (↑((DirectSum.decompose 𝒜 b) m)) = ↑((DirectSum.decompose ℬ (f b)) m) := by
    intro m b
    set 𝒜_sub := fun i => ↥(𝒜 i)
    let φ₁ : DirectSum ℕ 𝒜_sub →+ S :=
      { toFun := fun x => f (↑(x m) : R),
        map_zero' := by simp,
        map_add' := fun x y => by simp [DirectSum.add_apply, map_add] }
    let φ₂ : DirectSum ℕ 𝒜_sub →+ S :=
      { toFun := fun x => ↑((DirectSum.decompose ℬ (f ((DirectSum.decompose 𝒜).symm x))) m),
        map_zero' := by simp,
        map_add' := fun x y => by
          have hsymm := (DirectSum.decomposeAddEquiv 𝒜).symm.map_add x y
          simp only [DirectSum.decomposeAddEquiv_symm_apply] at hsymm
          rw [hsymm, map_add, DirectSum.decompose_add, DirectSum.add_apply]
          simp }
    have h_eq : φ₁ = φ₂ := by
      apply DirectSum.addHom_ext
      intro i y
      simp only [φ₁, φ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.decompose_symm_of]
      if h : i = m then
        subst h
        rw [DirectSum.of_eq_same]
        exact (DirectSum.decompose_of_mem_same ℬ (h_grade _ (↑y) y.prop)).symm
      else
        have h0 : (DirectSum.of 𝒜_sub i y) m = 0 :=
          DirectSum.of_eq_of_ne (β := 𝒜_sub) i m y (fun h' => h h'.symm)
        rw [h0, ZeroMemClass.coe_zero, map_zero]
        exact (DirectSum.decompose_of_mem_ne ℬ (h_grade i (↑y) y.prop) h).symm
    have := congr_fun (congr_arg DFunLike.coe h_eq) (DirectSum.decompose 𝒜 b)
    simp only [φ₁, φ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rwa [Equiv.symm_apply_apply] at this
  suffices h_zero : ∀ m : ℕ, m ≠ n → (DirectSum.decompose 𝒜 a) m = 0 by
    suffices ha_eq : a = ↑((DirectSum.decompose 𝒜 a) n) by
      rw [ha_eq]
      exact SetLike.coe_mem _
    apply (DirectSum.decompose 𝒜).injective
    rw [DirectSum.decompose_coe 𝒜 ((DirectSum.decompose 𝒜 a) n)]
    apply DFinsupp.ext
    intro m
    if h : m = n then
      cases h
      rw [DirectSum.of_eq_same]
    else
      rw [h_zero m h, DirectSum.of_eq_of_ne (β := fun i => ↥(𝒜 i)) n m _ h]
  intro m hm
  have h1 : f (↑((DirectSum.decompose 𝒜 a) m)) = 0 := by
    rw [naturality m a, DirectSum.decompose_of_mem_ne ℬ h_a (Ne.symm hm)]
  apply Subtype.val_injective
  apply h_inj
  rw [h1]
  simp

/--
[springer_pullback_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma springer_pullback_isIso_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  [CommRing ON]
  [IsDomain ON]
  [IsIntegrallyClosed ON]
  [IsNoetherianRing ON]
  [CommRing OTF]
  [IsDomain OTF]
  {D : SpringerResolutionData} [Algebra D.k ON] [Algebra D.k OTF]
  {𝒩_grade : ℕ → Submodule D.k ON} [GradedAlgebra 𝒩_grade]
  {F_grade : ℕ → Submodule D.k OTF} [GradedAlgebra F_grade]
  {p : ON →ₐ[D.k] OTF}
-- given
  (h_birational : ∃ φ : FractionRing ON ≃+* FractionRing OTF, ∀ r : ON, φ (algebraMap ON (FractionRing ON) r) = algebraMap OTF (FractionRing OTF) (p r))
  (h_proper : letI : Algebra ON OTF := p.toRingHom.toAlgebra; Algebra.IsIntegral ON OTF)
  (h_pres : ∀ n : ℕ, ∀ f : ON, f ∈ 𝒩_grade n → p f ∈ F_grade n) :
-- imply
  ∃ e : ON ≃ₐ[D.k] OTF, (∀ f : ON, e f = p f) ∧ IsGradedAlgEquiv 𝒩_grade F_grade e := by
-- proof
  let RD : ResolutionData D.k :=
    { OY := ON
      OX := OTF
      pStar := p.toRingHom
      hProper := h_proper
      hFracIso := h_birational }
  have hbij : Function.Bijective p := resolution_pullback_isIso_path (R := RD)
  refine ⟨AlgEquiv.ofBijective p hbij,
    fun f => AlgEquiv.ofBijective_apply p hbij f,
    fun n a => ?_⟩
  rw [AlgEquiv.ofBijective_apply]
  constructor
  · exact h_pres n a
  ·
    intro h_a
    exact graded_map_reflects_mem_path h_pres hbij.1 h_a

/--
[nilpotentCone_coordRing_isDomain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
@[path]
private lemma nilpotentCone_coordRing_isDomain_eq_path
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  [Field k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
  [LieAlgebra.IsSemisimple k 𝔤]
  [Module.Finite k 𝔤]
  {D : NilpotentConeCoordRingData k 𝔤} :
-- imply
  IsDomain D.coordRing := by
-- proof
  apply nilpotentCone_coordRing_isDomain D

/--
[SpringerResolutionData.closedEmbedding_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev SpringerResolutionData.closedEmbedding_eq
  {D : SpringerResolutionData}
  {y : D.CotangentBundle} :
  D.closedEmbedding y = (D.bundleProjection y, D.springerMap y) :=
  main


/--
[SpringerResolutionData.closedEmbedding_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev SpringerResolutionData.closedEmbedding_injective
  {D : SpringerResolutionData} :
  Function.Injective D.closedEmbedding :=
  closedEmbedding_injective_path


/--
[kirillovKostant_kernel](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev kirillovKostant_kernel
  (k : Type*)
  (𝔤 : Type*)
  [CommRing k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
  (f : 𝔤 →ₗ[k] k)
  (x : 𝔤) :
  (∀ y : 𝔤, (kirillovKostantForm k 𝔤 f).bilin x y = 0) ↔ x ∈ coadjointStabilizer k 𝔤 f :=
  kirillovKostant_kernel_path (k := k) (𝔤 := 𝔤) f x


/--
[kirillovKostant_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev kirillovKostant_closed
  (k : Type*)
  (𝔤 : Type*)
  [CommRing k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
  (f : 𝔤 →ₗ[k] k)
  (x y z : 𝔤) :
  f (Bracket.bracket y (Bracket.bracket x z)) + f (Bracket.bracket z (Bracket.bracket y x)) + f (Bracket.bracket x (Bracket.bracket z y)) = 0 :=
  kirillovKostant_closed_path (k := k) (𝔤 := 𝔤) f x y z


/--
[CoadjointOrbitData.mem_orbit_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev CoadjointOrbitData.mem_orbit_iff
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {data : CoadjointOrbitData k' 𝔤'}
  {f ξ : 𝔤' →ₗ[k'] k'} :
  ξ ∈ data.orbit f ↔ ∃ g : data.G, data.coadjointAction g f = ξ :=
  mem_orbit_iff_path (d := data) (f := f) (ξ := ξ)


/--
[CoadjointOrbitData.Ad_inv_cancel_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev CoadjointOrbitData.Ad_inv_cancel_left
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {data : CoadjointOrbitData k' 𝔤'}
  (g : data.G)
  (x : 𝔤') :
  (data.Ad g⁻¹) ((data.Ad g) x) = x :=
  ad_inv_cancel_left_path (d := data) g x


/--
[kirillovKostant_G_invariant](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev kirillovKostant_G_invariant
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  (data : CoadjointOrbitData k' 𝔤')
  (g : data.G)
  (f : 𝔤' →ₗ[k'] k')
  (y z : 𝔤') :
  data.coadjointAction g f (Bracket.bracket (data.Ad g y) (data.Ad g z)) = f (Bracket.bracket y z) :=
  kirillovKostant_G_invariant_path (d := data) g f y z


/--
[kirillovKostant_symplectic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev kirillovKostant_symplectic
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {data : CoadjointOrbitData k' 𝔤'}
  {f : 𝔤' →ₗ[k'] k'} :
  (∀ y z : 𝔤', f (Bracket.bracket y z) = - f (Bracket.bracket z y)) ∧ (∀ x : 𝔤', (∀ y : 𝔤', f (Bracket.bracket x y) = 0) ↔ x ∈ coadjointStabilizer k' 𝔤' f) ∧ (∀ (g : data.G) (y z : 𝔤'), data.coadjointAction g f (Bracket.bracket (data.Ad g y) (data.Ad g z)) = f (Bracket.bracket y z)) ∧ (∀ x y z : 𝔤', f (Bracket.bracket y (Bracket.bracket x z)) + f (Bracket.bracket z (Bracket.bracket y x)) + f (Bracket.bracket x (Bracket.bracket z y)) = 0) :=
  kirillovKostant_symplectic_path (d := data) (f := f)


/--
[even_sub_even_of_lt_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev even_sub_even_of_lt_ge_two
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {m n : ℕ}
  (hm : Even m)
  (hn : Even n)
  (hlt : n < m) :
  m - n ≥ 2 :=
  even_sub_even_of_lt_ge_two_path (k' := k') (𝔤' := 𝔤') (m := m) (n := n) hm hn hlt


/--
[normalVariety_singular_locus_codim_ge_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev normalVariety_singular_locus_codim_ge_two
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {R : Type*}
  [CommRing R]
  [IsDomain R]
  [IsNoetherianRing R]
  [IsIntegrallyClosed R]
  {𝔭 : Ideal R}
  [𝔭.IsPrime]
  (h𝔭 : 𝔭.height = 1) :
  IsRegularLocalRing (Localization.AtPrime 𝔭) :=
  normalVariety_singular_locus_codim_ge_two_path (k' := k') (𝔤' := 𝔤') (R := R) (𝔭 := 𝔭) h𝔭


/--
[ResolutionData.pStar_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev ResolutionData.pStar_injective
  [Field k]
  {R : ResolutionData k} :
  Function.Injective R.pStar :=
  pStar_injective_path (R := R)


/--
[resolution_pullback_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev resolution_pullback_surjective
  [Field k]
  {R : ResolutionData k} :
  Function.Surjective R.pStar :=
  resolution_pullback_surjective_path (R := R)


/--
[resolution_pullback_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev resolution_pullback_isIso
  [Field k]
  {R : ResolutionData k} :
  Function.Bijective R.pStar :=
  resolution_pullback_isIso_path (R := R)


/--
[graded_map_reflects_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev graded_map_reflects_mem
  [Field k]
  [CommRing R]
  [Algebra k R]
  [CommRing S]
  [Algebra k S]
  {𝒜 : ℕ → Submodule k R}
  [GradedAlgebra 𝒜]
  {ℬ : ℕ → Submodule k S}
  [GradedAlgebra ℬ]
  {f : R →ₐ[k] S}
  {n : ℕ}
  {a : R}
  (hf_grade : ∀ n, ∀ a ∈ 𝒜 n, f a ∈ ℬ n)
  (hf_inj : Function.Injective f)
  (ha : f a ∈ ℬ n) :
  a ∈ 𝒜 n :=
  graded_map_reflects_mem_path hf_grade hf_inj ha


/--
[springer_pullback_isIso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev springer_pullback_isIso
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  {D : SpringerResolutionData}
  {ON : Type*}
  [CommRing ON]
  [IsDomain ON]
  [Algebra D.k ON]
  [IsIntegrallyClosed ON]
  [IsNoetherianRing ON]
  {𝒩_grade : ℕ → Submodule D.k ON}
  [GradedAlgebra 𝒩_grade]
  {OTF : Type*}
  [CommRing OTF]
  [IsDomain OTF]
  [Algebra D.k OTF]
  {TF_grade : ℕ → Submodule D.k OTF}
  [GradedAlgebra TF_grade]
  {pstar : ON →ₐ[D.k] OTF}
  (hbirational : ∃ φ : FractionRing ON ≃+* FractionRing OTF, ∀ r : ON, φ (algebraMap ON (FractionRing ON) r) = algebraMap OTF (FractionRing OTF) (pstar r))
  (hproper : letI : Algebra ON OTF := pstar.toRingHom.toAlgebra; Algebra.IsIntegral ON OTF)
  (hpstar_preserves_grade : ∀ n : ℕ, ∀ f : ON, f ∈ 𝒩_grade n → pstar f ∈ TF_grade n) :
  ∃ e : ON ≃ₐ[D.k] OTF, (∀ f : ON, e f = pstar f) ∧ IsGradedAlgEquiv 𝒩_grade TF_grade e :=
  springer_pullback_isIso_path (k' := k') (𝔤' := 𝔤') hbirational hproper hpstar_preserves_grade


/--
[nilpotentCone_coordRing_isDomain](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BorelWeil.lean)
-/
public abbrev nilpotentCone_coordRing_isDomain_eq
  [CommRing k']
  [LieRing 𝔤']
  [LieAlgebra k' 𝔤']
  [Field k]
  [LieRing 𝔤]
  [LieAlgebra k 𝔤]
  [LieAlgebra.IsSemisimple k 𝔤]
  [Module.Finite k 𝔤]
  {D : NilpotentConeCoordRingData k 𝔤} :
  IsDomain D.coordRing :=
  nilpotentCone_coordRing_isDomain_eq_path (k' := k') (𝔤' := 𝔤') (D := D)


-- created on 2026-10-24
-- updated on 2026-12-21
