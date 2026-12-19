module
public import Class.v1.Atlas.GeometryOfManifolds.code.MoserDarboux
open Module FiniteDimensional Finset SymplecticLinearAlgebra DifferentialFormSpace


/--
[stdSymplForm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev stdSymplForm_apply
  {n : ℕ}
  {u v : (Fin n → ℝ) × (Fin n → ℝ)} :
-- imply
  stdSymplForm n u v = ∑ i : Fin n, (u.1 i * v.2 i - v.1 i * u.2 i) := by
-- proof
  simp [stdSymplForm, LinearMap.mk₂_apply]

/--
[stdSymplForm_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev stdSymplForm_alt
  {n : ℕ} :
-- imply
  (stdSymplForm n).IsAlt := by
-- proof
  intro v
  show ∑ i : Fin n, (v.1 i * v.2 i - v.1 i * v.2 i) = 0
  simp

/--
[stdSymplForm_separatingLeft](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev stdSymplForm_separatingLeft
  {n : ℕ} :
-- imply
  (stdSymplForm n).SeparatingLeft := by
-- proof
  intro x hx
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  ·
    have h := hx (0, Function.update 0 i 1)
    rw [stdSymplForm_apply] at h
    simp only [Pi.zero_apply, zero_mul, sub_zero] at h
    simpa [Finset.sum_ite_eq', Function.update_apply] using h
  ·
    have h := hx (Function.update 0 i 1, 0)
    rw [stdSymplForm_apply] at h
    simp only [Pi.zero_apply, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero] at h
    simpa [Finset.sum_ite_eq', Function.update_apply] using h

/--
[bilinForm_basis_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev bilinForm_basis_expand
  [AddCommGroup V]
  [Module ℝ V]
  [Fintype κ]
  {Ω : LinearMap.BilinForm ℝ V}
  {B : Basis κ ℝ V}
  {u v : V} :
-- imply
  Ω u v = ∑ i, ∑ j, B.repr u i * B.repr v j * Ω (B i) (B j) := by
-- proof
  conv_lhs => rw [← B.sum_repr u]
  rw [LinearMap.BilinForm.sum_left]
  congr 1; ext i
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  conv_lhs => rw [← B.sum_repr v]
  rw [LinearMap.BilinForm.sum_right]
  rw [Finset.mul_sum]
  congr 1; ext j
  rw [map_smul, smul_eq_mul]
  ring

/--
[linear_darboux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev linear_darboux
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {Ω : LinearMap.BilinForm ℝ V}
-- given
  (h : IsSymplecticForm Ω) :
-- imply
  ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ)), ∀ u v, Ω u v = stdSymplForm n (φ u) (φ v) := by
-- proof
  obtain ⟨n, e, f, hdim, hee, hff, hef, hli, hspan⟩ := symplectic_standard_basis h
  let B : Basis (Fin n ⊕ Fin n) ℝ V := Basis.mk hli hspan
  let ψ₁ : V ≃ₗ[ℝ] (Fin n ⊕ Fin n → ℝ) := B.equivFun
  let ψ₂ : (Fin n ⊕ Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ
  let φ : V ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) := ψ₁.trans ψ₂
  refine ⟨n, φ, ?_⟩
  have hB : ∀ i, B i = Sum.elim e f i := fun i => Basis.mk_apply hli hspan i
  have hφ : ∀ v : V, φ v = (fun i => B.repr v (Sum.inl i), fun i => B.repr v (Sum.inr i)) := by
    intro v; rfl
  intro u v
  rw [stdSymplForm_apply, bilinForm_basis_expand (Ω := Ω) (B := B) (u := u) (v := v)]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, hB, Sum.elim_inl, Sum.elim_inr]
  simp only [hee, hff, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hfe : ∀ i j, Ω (f i) (e j) = if i = j then -1 else 0 := by
    intro i j
    rw [sympl_skew h.alt (f i) (e j), hef j i]
    split
    · simp_all
    · simp_all [Ne.symm]
  simp only [hef, hfe]
  rw [hφ u, hφ v]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/--
[IsIsotopic.toIsDeformationEquivalent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev IsIsotopic.toIsDeformationEquivalent
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF] [TopologicalSpace (Ω 2)]
  {ω₀ ω₁ : Ω 2}
-- given
  (h : IsIsotopic (VF := VF) ω₀ ω₁) :
-- imply
  IsDeformationEquivalent (VF := VF) ω₀ ω₁ := by
-- proof
  obtain ⟨ω, hcont, hclosed, hnd, h0, h1, _⟩ := h
  exact ⟨ω, hcont, hclosed, hnd, h0, h1⟩

/--
[moser_lie_deriv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev moser_lie_deriv_eq
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {t : ℝ}
-- given
  (s : MoserSetup (Ω := Ω) (VF := VF))
  (h : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  inst.L (s.X_t t) (s.ω_t t) = -inst.d (s.α_t t) := by
-- proof
  rw [cartan_formula (s.X_t t) (s.ω_t t)]
  rw [s.X_t_eq t h]
  rw [s.closed_t t h, ι_zero_val, add_zero]
  simpa using inst.d_smul (-1 : ℝ) (s.α_t t)

/--
[moser_transport_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev moser_transport_zero
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {t : ℝ}
-- given
  (s : MoserSetup (Ω := Ω) (VF := VF))
  (h : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  inst.L (s.X_t t) (s.ω_t t) + s.dω_dt t = 0 := by
-- proof
  rw [moser_lie_deriv_eq s h, s.defining_eq t h]
  exact neg_add_cancel _

/--
[moser_flow_transport_const](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev moser_flow_transport_const
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {s : MoserSetup (Ω := Ω) (VF := VF)}
  {f : MoserFlow s} :
-- imply
  (∀ t, t ∈ Set.Icc (0 : ℝ) 1 → inst.L (s.X_t t) (s.ω_t t) + s.dω_dt t = 0) →
    ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → (f.ρ t).pullback (s.ω_t t) = s.ω_t 0 := by
-- proof
  intro htransport
  apply f.deriv_zero_const
  intro t ht
  rw [f.flow_ode t ht, htransport t ht]
  have := (f.ρ t).pullback_smul (0 : ℝ) (0 : Ω 2)
  simp [zero_smul] at this
  exact this

/--
[moser_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev moser_theorem
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {s : MoserSetup (Ω := Ω) (VF := VF)}
  {f : MoserFlow s} :
-- imply
  (∀ {p : ℕ} (α : Ω p), (f.ρ 0).pullback α = α) ∧
    (∀ t, t ∈ Set.Icc (0 : ℝ) 1 → (f.ρ t).pullback (s.ω_t t) = s.ω_t 0) :=
-- proof
  ⟨f.ρ_zero, moser_flow_transport_const (s := s) (f := f) (fun _ h => moser_transport_zero s h)⟩

/--
[interpolating_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev interpolating_closed
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0) :
-- imply
  inst.d ((1 - t) • ω₀ + t • ω₁) = 0 := by
-- proof
  rw [inst.d_add, inst.d_smul, inst.d_smul, h₀, h₁,
    smul_zero, smul_zero, add_zero]

/--
[contraction_interpolation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev contraction_interpolation
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2}
  {t : ℝ} :
-- imply
  inst.ι X ((1 - t) • ω₀ + t • ω₁) = (1 - t) • inst.ι X ω₀ + t • inst.ι X ω₁ := by
-- proof
  rw [inst.ι_add, inst.ι_smul, inst.ι_smul]

/--
[contraction_interpolation_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev contraction_interpolation_zero
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2} :
-- imply
  inst.ι X ((1 - (0 : ℝ)) • ω₀ + (0 : ℝ) • ω₁) = inst.ι X ω₀ := by
-- proof
  rw [contraction_interpolation]
  simp

/--
[contraction_interpolation_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev contraction_interpolation_one
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2} :
-- imply
  inst.ι X ((1 - (1 : ℝ)) • ω₀ + (1 : ℝ) • ω₁) = inst.ι X ω₁ := by
-- proof
  rw [contraction_interpolation]
  simp

/--
[interpolated_form_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev interpolated_form_nondegenerate
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  Function.Injective (fun X : VF => inst.ι X ((1 - t) • ω₀ + t • ω₁)) :=
-- proof
  (inferInstance : HasFiniteDimContraction Ω VF).interpolated_contraction_injective
    ω₀ ω₁ h₀ h₁ h₂ h₃ t h₄

/--
[interpolated_form_contraction_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev interpolated_form_contraction_surjective
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  Function.Surjective (fun X : VF => inst.ι X ((1 - t) • ω₀ + t • ω₁)) :=
-- proof
  (inferInstance : HasFiniteDimContraction Ω VF).contraction_surjective_of_injective _
    (interpolated_form_nondegenerate (ω₀ := ω₀) (ω₁ := ω₁) (t := t) h₀ h₁ h₂ h₃ h₄)

/--
[local_moser_interior_product_solvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev local_moser_interior_product_solvable
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {α : Ω 1}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : inst.d α = ω₁ - ω₀)
  (h₅ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  ∃ X : VF, inst.ι X ((1 - t) • ω₀ + t • ω₁) = -α :=
-- proof
  (fun _ => interpolated_form_contraction_surjective (ω₀ := ω₀) (ω₁ := ω₁) (t := t)
    h₀ h₁ h₂ h₃ h₅ (-α)) h₄

/--
[local_moser_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
public abbrev local_moser_theorem
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : ∃ α : Ω 1, inst.d α = ω₁ - ω₀)
  (h₅ : ∀ s : MoserSetup (Ω := Ω) (VF := VF), MoserFlow s) :
-- imply
  ∃ φ : DFSMorphism Ω VF Ω VF, φ.pullback ω₁ = ω₀ := by
-- proof
  obtain ⟨α, hα⟩ := h₄
  have hsolve : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    ∃ X : VF, inst.ι X ((1 - t) • ω₀ + t • ω₁) = -α :=
    fun t ht => local_moser_interior_product_solvable (ω₀ := ω₀) (ω₁ := ω₁) (α := α) (t := t)
      h₀ h₁ h₂ h₃ hα ht
  have hinst : Nonempty VF :=
    ⟨(hsolve 0 ⟨le_refl _, zero_le_one⟩).choose⟩
  let X_t (t : ℝ) : VF :=
    if h : t ∈ Set.Icc (0 : ℝ) 1 then (hsolve t h).choose else Classical.arbitrary VF
  have hX_t : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 →
    inst.ι (X_t t) ((1 - t) • ω₀ + t • ω₁) = -α := by
    intro t ht
    simp only [X_t, dite_eq_left ht]
    exact (hsolve t ht).choose_spec
  let setup : MoserSetup (Ω := Ω) (VF := VF) :=
    { ω_t := fun t => (1 - t) • ω₀ + t • ω₁
      closed_t := fun t _ => interpolating_closed h₀ h₁
      α_t := fun _ => α
      dω_dt := fun _ => ω₁ - ω₀
      derivative_consistency := by
        intro t s _ _
        simp [smul_sub, sub_smul]
        abel
      defining_eq := fun _ _ => hα
      X_t := X_t
      X_t_eq := hX_t }
  let f : MoserFlow setup := h₅ setup
  have hmoser := moser_theorem (s := setup) (f := f)
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have htransport := hmoser.2 1 h1_mem
  have hω1 : setup.ω_t 1 = ω₁ := by simp [setup]
  have hω0 : setup.ω_t 0 = ω₀ := by simp [setup]
  rw [hω1, hω0] at htransport
  exact ⟨f.ρ 1, htransport⟩

/--
[stdSymplForm_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {u v : (Fin n → ℝ) × (Fin n → ℝ)} :
-- imply
  stdSymplForm n u v = ∑ i : Fin n, (u.1 i * v.2 i - v.1 i * u.2 i) :=
-- proof
  stdSymplForm_apply

/--
[stdSymplForm_alt](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma stdSymplForm_alt_path
  {n : ℕ} :
-- imply
  (stdSymplForm n).IsAlt :=
-- proof
  stdSymplForm_alt

/--
[stdSymplForm_separatingLeft](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma stdSymplForm_separatingLeft_path
  {n : ℕ} :
-- imply
  (stdSymplForm n).SeparatingLeft :=
-- proof
  stdSymplForm_separatingLeft

/--
[bilinForm_basis_expand](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma bilinForm_basis_expand_path
  [AddCommGroup V]
  [Module ℝ V]
  [Fintype κ]
  {Ω : LinearMap.BilinForm ℝ V}
  {B : Basis κ ℝ V}
  {u v : V} :
-- imply
  Ω u v = ∑ i, ∑ j, B.repr u i * B.repr v j * Ω (B i) (B j) :=
-- proof
  bilinForm_basis_expand

/--
[linear_darboux](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma linear_darboux_path
  [AddCommGroup V]
  [Module ℝ V]
  [FiniteDimensional ℝ V]
  {Ω : LinearMap.BilinForm ℝ V}
-- given
  (h : IsSymplecticForm Ω) :
-- imply
  ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ)), ∀ u v, Ω u v = stdSymplForm n (φ u) (φ v) :=
-- proof
  linear_darboux h

/--
[IsIsotopic.toIsDeformationEquivalent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma toIsDeformationEquivalent_path
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF] [TopologicalSpace (Ω 2)]
  {ω₀ ω₁ : Ω 2}
-- given
  (h : IsIsotopic (VF := VF) ω₀ ω₁) :
-- imply
  IsDeformationEquivalent (VF := VF) ω₀ ω₁ :=
-- proof
  h.toIsDeformationEquivalent

/--
[moser_lie_deriv_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma moser_lie_deriv_eq_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {t : ℝ}
-- given
  (s : MoserSetup (Ω := Ω) (VF := VF))
  (h : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  inst.L (s.X_t t) (s.ω_t t) = -inst.d (s.α_t t) :=
-- proof
  moser_lie_deriv_eq s h

/--
[moser_transport_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma moser_transport_zero_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {t : ℝ}
-- given
  (s : MoserSetup (Ω := Ω) (VF := VF))
  (h : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  inst.L (s.X_t t) (s.ω_t t) + s.dω_dt t = 0 :=
-- proof
  moser_transport_zero s h

/--
[moser_flow_transport_const](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma moser_flow_transport_const_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {s : MoserSetup (Ω := Ω) (VF := VF)}
  {f : MoserFlow s} :
-- imply
  (∀ t, t ∈ Set.Icc (0 : ℝ) 1 → inst.L (s.X_t t) (s.ω_t t) + s.dω_dt t = 0) →
    ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → (f.ρ t).pullback (s.ω_t t) = s.ω_t 0 :=
-- proof
  moser_flow_transport_const (s := s) (f := f)

/--
[moser_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma moser_theorem_path
  {Ω : ℕ → Type*} [DifferentialFormSpace Ω VF]
  {s : MoserSetup (Ω := Ω) (VF := VF)}
  {f : MoserFlow s} :
-- imply
  (∀ {p : ℕ} (α : Ω p), (f.ρ 0).pullback α = α) ∧
    (∀ t, t ∈ Set.Icc (0 : ℝ) 1 → (f.ρ t).pullback (s.ω_t t) = s.ω_t 0) :=
-- proof
  moser_theorem (s := s) (f := f)

/--
[interpolating_closed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma interpolating_closed_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0) :
-- imply
  inst.d ((1 - t) • ω₀ + t • ω₁) = 0 :=
-- proof
  interpolating_closed h₀ h₁

/--
[contraction_interpolation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma contraction_interpolation_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2}
  {t : ℝ} :
-- imply
  inst.ι X ((1 - t) • ω₀ + t • ω₁) = (1 - t) • inst.ι X ω₀ + t • inst.ι X ω₁ :=
-- proof
  contraction_interpolation

/--
[contraction_interpolation_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma contraction_interpolation_zero_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2} :
-- imply
  inst.ι X ((1 - (0 : ℝ)) • ω₀ + (0 : ℝ) • ω₁) = inst.ι X ω₀ :=
-- proof
  contraction_interpolation_zero

/--
[contraction_interpolation_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma contraction_interpolation_one_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF]
  {X : VF}
  {ω₀ ω₁ : Ω 2} :
-- imply
  inst.ι X ((1 - (1 : ℝ)) • ω₀ + (1 : ℝ) • ω₁) = inst.ι X ω₁ :=
-- proof
  contraction_interpolation_one

/--
[interpolated_form_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma interpolated_form_nondegenerate_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  Function.Injective (fun X : VF => inst.ι X ((1 - t) • ω₀ + t • ω₁)) :=
-- proof
  interpolated_form_nondegenerate h₀ h₁ h₂ h₃ h₄

/--
[interpolated_form_contraction_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma interpolated_form_contraction_surjective_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  Function.Surjective (fun X : VF => inst.ι X ((1 - t) • ω₀ + t • ω₁)) :=
-- proof
  interpolated_form_contraction_surjective h₀ h₁ h₂ h₃ h₄

/--
[local_moser_interior_product_solvable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma local_moser_interior_product_solvable_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
  {α : Ω 1}
  {t : ℝ}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : inst.d α = ω₁ - ω₀)
  (h₅ : t ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  ∃ X : VF, inst.ι X ((1 - t) • ω₀ + t • ω₁) = -α :=
-- proof
  local_moser_interior_product_solvable h₀ h₁ h₂ h₃ h₄ h₅

/--
[local_moser_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/MoserDarboux.lean)
-/
@[path]
private lemma local_moser_theorem_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [HasFiniteDimContraction Ω VF]
  {ω₀ ω₁ : Ω 2}
-- given
  (h₀ : inst.d ω₀ = 0)
  (h₁ : inst.d ω₁ = 0)
  (h₂ : Function.Injective (fun X => inst.ι X ω₀))
  (h₃ : Function.Injective (fun X => inst.ι X ω₁))
  (h₄ : ∃ α : Ω 1, inst.d α = ω₁ - ω₀)
  (h₅ : ∀ s : MoserSetup (Ω := Ω) (VF := VF), MoserFlow s) :
-- imply
  ∃ φ : DFSMorphism Ω VF Ω VF, φ.pullback ω₁ = ω₀ :=
-- proof
  local_moser_theorem h₀ h₁ h₂ h₃ h₄ h₅


-- created on 2026-10-23
-- updated on 2026-12-19
