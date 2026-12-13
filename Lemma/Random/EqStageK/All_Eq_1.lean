import Def.Dynamics.PolicyTrajectory.ContinuousAction
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model


/--
The stage kernel of the continuous-action trajectory model `M` puts no mass on rewards outside `[-R, R]`.
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
-- given
  (θ : Θ)
  (y : 𝒮) :
-- imply
  let R := M.toStochasticMDP.reward_bdd.choose
  M.stageK θ y {z | z.1 ∉ Set.Icc (-R) R} = 0 := by
-- proof
  set R := M.toStochasticMDP.reward_bdd.choose
  have hR : ∀ p, (M.reward p : Measure ℝ) (Set.Icc (-R) R) = 1 :=
    M.toStochasticMDP.reward_bdd.choose_spec
  dsimp only
  have hs : MeasurableSet {z : 𝒮 × 𝒜 × ℝ | z.2.2 ∉ Set.Icc (-R) R} :=
    (measurableSet_Icc.compl).preimage measurable_snd.snd
  unfold Model.stageK
  have hs' : MeasurableSet {z : ℝ × 𝒮 × 𝒜 | z.1 ∉ Set.Icc (-R) R} :=
    (measurableSet_Icc.compl).preimage measurable_fst
  rw [Kernel.map_apply' _ (by fun_prop) _ hs']
  show (Kernel.deterministic id measurable_id ×ₖ Kernel.compProd (M.kernel θ) M.rewardK) y
    {z : 𝒮 × 𝒜 × ℝ | z.2.2 ∉ Set.Icc (-R) R} = 0
  rw [Kernel.prod_apply, Kernel.deterministic_apply, id, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hs, Kernel.compProd_apply (measurable_prodMk_left hs)]
  have h : ∀ b, (M.reward (y, b) : Measure ℝ) (Prod.mk b ⁻¹' (Prod.mk y ⁻¹'
      {z : 𝒮 × 𝒜 × ℝ | z.2.2 ∉ Set.Icc (-R) R})) = 0 := by
    intro b
    have hset :
      Prod.mk b ⁻¹' (Prod.mk y ⁻¹'
        {z : 𝒮 × 𝒜 × ℝ | z.2.2 ∉ Set.Icc (-R) R}) =
        (Set.Icc (-R) R)ᶜ := by
      ext ρ
      simp
    rw [hset, measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ,
      hR (y, b), tsub_self]
  apply Eq.trans _ (lintegral_zero (μ := (M.kernel θ) y))
  apply lintegral_congr
  intro b
  simpa [Model.rewardK] using h b


-- created on 2026-10-20
-- updated on 2026-12-13