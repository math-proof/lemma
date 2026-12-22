import Mathlib
import Initialize.Tactic.Attr.Basic
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology


noncomputable def quo (F G : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) (fun w => F w / G w)

private lemma local_factor {F G : ℂ → ℂ} {z : ℂ}
-- given
  (h₀ : AnalyticAt ℂ F z) (h₁ : AnalyticAt ℂ G z)
  (h₂ : ¬ (∀ᶠ w in 𝓝 z, G w = 0)) (h₃ : analyticOrderAt G z ≤ analyticOrderAt F z) :
-- imply
  ∃ q : ℂ → ℂ, AnalyticAt ℂ q z ∧ ∀ᶠ w in 𝓝 z, F w = q w * G w := by
-- proof
  have hGtop : analyticOrderAt G z ≠ ⊤ := by
    simpa only [ne_eq, analyticOrderAt_eq_top] using h₂
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hGtop
  obtain ⟨u, hu, hu0, hGu⟩ := h₁.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨v, hv, hFv⟩ : ∃ v : ℂ → ℂ, AnalyticAt ℂ v z ∧ ∀ᶠ w in 𝓝 z, F w = (w - z) ^ n • v w := by
    apply (natCast_le_analyticOrderAt h₀).mp
    simpa only [hn] using h₃
  refine ⟨fun w => v w / u w, hv.div hu hu0, ?_⟩
  have hune : ∀ᶠ w in 𝓝 z, u w ≠ 0 := hu.continuousAt.eventually_ne hu0
  filter_upwards [hGu, hFv, hune] with w hGw hFw huw
  rw [hFw, hGw, smul_eq_mul, smul_eq_mul]
  field_simp

private lemma quo_eq {F G q : ℂ → ℂ} {z : ℂ}
-- given
  (h₀ : AnalyticAt ℂ q z) (h₁ : ∀ᶠ w in 𝓝 z, F w = q w * G w)
  (h₂ : ∀ᶠ w in 𝓝[≠] z, G w ≠ 0) :
-- imply
  quo F G z = q z := by
-- proof
  apply Filter.Tendsto.limUnder_eq
  have h1 : q =ᶠ[𝓝[≠] z] (fun w => F w / G w) := by
    filter_upwards [h₂, h₁.filter_mono nhdsWithin_le_nhds] with w hGw hw
    rw [hw, mul_div_cancel_right₀ _ hGw]
  refine (h₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1

private lemma quo_analytic {F G : ℂ → ℂ} {U : Set ℂ}
-- given
  (h₀ : IsOpen U)
  (h₁ : ∀ z ∈ U, AnalyticAt ℂ F z) (h₂ : ∀ z ∈ U, AnalyticAt ℂ G z)
  (h₃ : ∀ z ∈ U, ¬ (∀ᶠ w in 𝓝 z, G w = 0))
  (h₄ : ∀ z ∈ U, analyticOrderAt G z ≤ analyticOrderAt F z) (z : ℂ) (h₅ : z ∈ U) :
-- imply
  AnalyticAt ℂ (quo F G) z ∧ F z = quo F G z * G z := by
-- proof
  obtain ⟨q, hq, hfac⟩ := local_factor (h₁ z h₅) (h₂ z h₅) (h₃ z h₅) (h₄ z h₅)
  have hGne : ∀ w ∈ U, ∀ᶠ v in 𝓝[≠] w, G v ≠ 0 := fun w hw =>
    (h₂ w hw).eventually_eq_zero_or_eventually_ne_zero.resolve_left (h₃ w hw)
  have heq : ∀ᶠ w in 𝓝 z, quo F G w = q w := by
    filter_upwards [hq.eventually_analyticAt, hfac.eventually_nhds, h₀.mem_nhds h₅] with w hqw hfw hwU
    exact quo_eq hqw hfw (hGne w hwU)
  refine ⟨hq.congr (EventuallyEq.symm heq), ?_⟩
  have h1 := heq.self_of_nhds
  have h2 := hfac.self_of_nhds
  rwa [h1]

private lemma analyticAt_of_mdiff {P : ℍ → ℂ} {z : ℂ}
-- given
  (h₀ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) P) (h₁ : z.im > 0) :
-- imply
  AnalyticAt ℂ (P ∘ ofComplex) z :=
-- proof
  (UpperHalfPlane.mdifferentiable_iff.mp h₀).analyticAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h₁)

private lemma vanish {P : ℍ → ℂ} {W : Set ℍ} {τ₀ : ℍ}
-- given
  (h₀ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) P) (h₁ : IsOpen W)
  (h₂ : τ₀ ∈ W) (h₃ : ∀ τ ∈ W, P τ = 0) :
-- imply
  ∀ τ, P τ = 0 := by
-- proof
  have hPa : AnalyticOnNhd ℂ (P ∘ ofComplex) {z : ℂ | z.im > 0} := fun z hz => analyticAt_of_mdiff h₀ hz
  have hconn : IsPreconnected {z : ℂ | z.im > 0} := (convex_halfSpace_im_gt 0).isPreconnected
  have hW' : IsOpen ((fun x : ℍ => (x : ℂ)) '' W) := isOpenEmbedding_coe.isOpenMap _ h₁
  have hnhds : (P ∘ ofComplex) =ᶠ[𝓝 (τ₀ : ℂ)] 0 := by
    filter_upwards [hW'.mem_nhds ⟨τ₀, h₂, rfl⟩]
    rintro _ ⟨σ, hσ, rfl⟩
    simp [ofComplex_apply, h₃ σ hσ]
  have hEq := hPa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn τ₀.im_pos hnhds
  intro τ
  have := hEq τ.im_pos
  simpa [ofComplex_apply] using this

/--
[ModularForm_exists_modularForm_mul_eq_of_analyticOrderAt_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_ModularForm_exists_modularForm_mul_eq_of_analyticOrderAt_le.lean)
-/
@[path]
private lemma main
  {N : ℕ}
  {a b c : ℤ}
  {Φ : ModularForm (CongruenceSubgroup.Gamma0 N) a}
  {Ψ : ModularForm (CongruenceSubgroup.Gamma0 N) b}
-- given
  (h₀ : b + c = a)
  (h₁ : Ψ ≠ 0)
  (h₂ : ∀ τ : UpperHalfPlane, analyticOrderAt ((Ψ : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex) (τ : ℂ) ≤ analyticOrderAt ((Φ : UpperHalfPlane → ℂ) ∘ UpperHalfPlane.ofComplex) (τ : ℂ))
  (h₃ : ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∃ C : ℝ, ∀ᶠ τ : UpperHalfPlane in UpperHalfPlane.atImInfty, ‖((Φ : UpperHalfPlane → ℂ) ∣[a] (A : GL (Fin 2) ℝ)) τ‖ ≤ C * ‖((Ψ : UpperHalfPlane → ℂ) ∣[b] (A : GL (Fin 2) ℝ)) τ‖) :
-- imply
  ∃ f : ModularForm (CongruenceSubgroup.Gamma0 N) c, ∀ τ : UpperHalfPlane, f τ * Ψ τ = Φ τ := by
  classical
    set Φ' : ℂ → ℂ := (Φ : ℍ → ℂ) ∘ ofComplex with hΦ'
    set Ψ' : ℂ → ℂ := (Ψ : ℍ → ℂ) ∘ ofComplex with hΨ'
    have hUo : IsOpen {z : ℂ | z.im > 0} := isOpen_lt continuous_const Complex.continuous_im
    have hUconn : IsPreconnected {z : ℂ | z.im > 0} := (convex_halfSpace_im_gt 0).isPreconnected
    have hΦa : ∀ z ∈ {z : ℂ | z.im > 0}, AnalyticAt ℂ Φ' z := fun z hz => analyticAt_of_mdiff Φ.holo' hz
    have hΨa : ∀ z ∈ {z : ℂ | z.im > 0}, AnalyticAt ℂ Ψ' z := fun z hz => analyticAt_of_mdiff Ψ.holo' hz
    have hΨ0 : ∀ z ∈ {z : ℂ | z.im > 0}, ¬ (∀ᶠ w in 𝓝 z, Ψ' w = 0) := by
-- proof
      intro z hz hloc
      apply h₁
      have hEq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (f := Ψ') (U := {z : ℂ | z.im > 0}) (fun w hw => hΨa w hw) hUconn hz hloc
      refine DFunLike.ext Ψ 0 fun τ => ?_
      have := hEq τ.im_pos
      simpa [hΨ', ofComplex_apply] using this
    have hle : ∀ z ∈ {z : ℂ | z.im > 0}, analyticOrderAt Ψ' z ≤ analyticOrderAt Φ' z :=
      fun z hz => h₂ ⟨z, hz⟩
    have hF := quo_analytic hUo hΦa hΨa hΨ0 hle
    set F : ℂ → ℂ := quo Φ' Ψ' with hFdef
    let f (τ : ℍ) : ℂ := F τ
    have hfΨ : ∀ τ : ℍ, f τ * Ψ τ = Φ τ := fun τ => by
      have := (hF τ τ.im_pos).2
      simp only [hΦ', hΨ', Function.comp_apply, ofComplex_apply] at this
      exact this.symm
    have hfΨfun : f * (Ψ : ℍ → ℂ) = (Φ : ℍ → ℂ) := funext hfΨ
    have hf_mdiff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      have h1 : DifferentiableOn ℂ F {z : ℂ | z.im > 0} := fun z hz =>
        (hF z hz).1.differentiableAt.differentiableWithinAt
      refine h1.congr fun z hz => ?_
      exact congrArg F (by rw [ofComplex_apply_of_im_pos hz])
    have hcb : c + b = a := by rw [add_comm c b, h₀]
    have hf_slash : ∀ γ ∈ Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 N),
        f ∣[c] γ = f := by
      rintro _ ⟨γ₀, hγ₀, rfl⟩
      have hmem : (Matrix.SpecialLinearGroup.mapGL ℝ γ₀) ∈
        Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma0 N) := ⟨γ₀, hγ₀, rfl⟩
      change f ∣[c] γ₀ = f
      have hΨinv : (Ψ : ℍ → ℂ) ∣[b] γ₀ = Ψ := SlashInvariantForm.slash_action_eqn Ψ _ hmem
      have hΦinv : (Φ : ℍ → ℂ) ∣[a] γ₀ = Φ := SlashInvariantForm.slash_action_eqn Φ _ hmem
      have hprod : (f ∣[c] γ₀) * (Ψ : ℍ → ℂ) = Φ := calc
        _ = (f ∣[c] γ₀) * ((Ψ : ℍ → ℂ) ∣[b] γ₀) := by rw [hΨinv]
        _ = (f * (Ψ : ℍ → ℂ)) ∣[c + b] γ₀ := by rw [ModularForm.mul_slash_SL2]
        _ = (Φ : ℍ → ℂ) ∣[a] γ₀ := by rw [hfΨfun, hcb]
        _ = Φ := hΦinv
      have hD : ∀ τ, (f ∣[c] γ₀ - f) τ * Ψ τ = 0 := fun τ => by
        have h1 := congrFun hprod τ
        simp only [Pi.mul_apply] at h1
        rw [Pi.sub_apply, sub_mul, h1, hfΨ τ, sub_self]
      have hDm : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∣[c] γ₀ - f) := by
        have := hf_mdiff.slash c (γ₀ : GL (Fin 2) ℝ)
        exact this.sub hf_mdiff
      by_contra hne
      have hex : ∃ τ, (f ∣[c] γ₀ - f) τ ≠ 0 := by
        by_contra hall
        exact hne (sub_eq_zero.mp (funext fun τ => not_not.mp (not_exists.mp hall τ)))
      obtain ⟨τ₀, hτ₀⟩ := hex
      have hWo : IsOpen {τ : ℍ | (f ∣[c] γ₀ - f) τ ≠ 0} := isOpen_ne_fun hDm.continuous continuous_const
      have hΨW : ∀ τ ∈ {τ : ℍ | (f ∣[c] γ₀ - f) τ ≠ 0}, Ψ τ = 0 := fun τ hτ =>
        (mul_eq_zero.mp (hD τ)).resolve_left hτ
      have hall := vanish Ψ.holo' hWo hτ₀ hΨW
      refine h₁ (DFunLike.ext Ψ 0 hall)
    have hcusp' : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[c] γ) := by
      intro γ
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      obtain ⟨C, hC⟩ := h₃ γ
      obtain ⟨T, hT⟩ := (atImInfty_mem _).mp hC
      refine ⟨C, T + 1, fun τ hτ => ?_⟩
      by_contra hlt'
      have hlt : C < ‖(f ∣[c] γ) τ‖ := not_le.mp hlt'
      set G : ℍ → ℂ := f ∣[c] γ with hG
      set ΨA : ℍ → ℂ := (Ψ : ℍ → ℂ) ∣[b] γ with hΨA
      have hprodA : G * ΨA = (Φ : ℍ → ℂ) ∣[a] γ := by
        rw [hG, hΨA, ← ModularForm.mul_slash_SL2, hfΨfun, hcb]
      have hΨA_mdiff : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ΨA := by
        have := Ψ.holo'.slash b (γ : GL (Fin 2) ℝ)
        exact this
      have hG_cont : Continuous G := (hf_mdiff.slash c (γ : GL (Fin 2) ℝ)).continuous
      have hWo : IsOpen {σ : ℍ | ‖G σ‖ > C ∧ σ.im > T} :=
        (isOpen_lt continuous_const hG_cont.norm).inter (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
      have hΨAW : ∀ σ ∈ {σ : ℍ | ‖G σ‖ > C ∧ σ.im > T}, ΨA σ = 0 := by
        rintro σ ⟨h1, h2⟩
        have hb := hT σ h2.le
        change ‖((Φ : ℍ → ℂ) ∣[a] γ) σ‖ ≤ C * ‖ΨA σ‖ at hb
        rw [← hprodA, Pi.mul_apply, norm_mul] at hb
        have hn : ‖ΨA σ‖ ≤ 0 := by nlinarith [norm_nonneg (ΨA σ), norm_nonneg (G σ)]
        refine norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
      have hΨA0 : ∀ σ, ΨA σ = 0 := vanish hΨA_mdiff hWo ⟨hlt, by linarith⟩ hΨAW
      apply h₁
      refine DFunLike.ext Ψ 0 fun σ => ?_
      have hback : (Ψ : ℍ → ℂ) = ΨA ∣[b] γ⁻¹ := by
        rw [hΨA, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
      have := congrFun hback σ
      rw [this, ModularForm.SL_slash_apply, hΨA0, zero_mul]
      rfl
    refine ⟨{ toFun := f, slash_action_eq' := hf_slash, holo' := hf_mdiff,
              bdd_at_cusps' := fun {cc} hc => ?_ }, hfΨ⟩
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr fun γ _ => hcusp' γ


-- created on 2026-10-23
-- updated on 2026-12-22
