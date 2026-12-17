module
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.LaplaceTransform.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory


/--
[LaplaceConvergent.const_smul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s c : ℂ}
-- given
  (h₀ : LaplaceConvergent f s) :
-- imply
  LaplaceConvergent (fun t => c • f t) s := by
-- proof
  unfold LaplaceConvergent at h₀ ⊢
  refine (h₀.smul c).congr ?_
  filter_upwards with t
  exact smul_comm c ((Complex.exp <| -s * (t : ℂ))) (f t)

/--
[hasLaplace_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_zero_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℂ} :
-- imply
  HasLaplace (fun _ : ℝ => (0 : E)) s 0 := by
-- proof
  refine ⟨?_, ?_⟩
  ·
    unfold LaplaceConvergent
    simpa only [smul_zero] using
      (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : E)) (Set.Ioi 0))
  ·
    unfold laplace
    simp only [smul_zero, integral_zero]

/--
[hasLaplace_add](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_add_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℝ → E}
  {s : ℂ}
-- given
  (h₀ : LaplaceConvergent f s)
  (h₁ : LaplaceConvergent g s) :
-- imply
  HasLaplace (f + g) s (laplace f s + laplace g s) := by
-- proof
  refine ⟨?_, ?_⟩
  ·
    simpa only [LaplaceConvergent, Pi.add_apply, smul_add] using! h₀.add h₁
  ·
    unfold laplace
    simp only [Pi.add_apply, smul_add]
    exact integral_add h₀ h₁

/--
[hasLaplace_sub](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_sub_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℝ → E}
  {s : ℂ}
-- given
  (h₀ : LaplaceConvergent f s)
  (h₁ : LaplaceConvergent g s) :
-- imply
  HasLaplace (f - g) s (laplace f s - laplace g s) := by
-- proof
  refine ⟨?_, ?_⟩
  ·
    simpa only [LaplaceConvergent, Pi.sub_apply, smul_sub] using! h₀.sub h₁
  ·
    unfold laplace
    simp only [Pi.sub_apply, smul_sub]
    exact integral_sub h₀ h₁

/--
[hasLaplace_const_smul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_const_smul_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s c : ℂ}
-- given
  (h₀ : LaplaceConvergent f s) :
-- imply
  HasLaplace (fun t => c • f t) s (c • laplace f s) := by
-- proof
  refine ⟨main (c := c) h₀, ?_⟩
  unfold laplace
  simp only [smul_comm _ c]
  exact Integrable.integral_smul c h₀

/--
[LaplaceConvergent.mono_re](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma mono_re_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s w : ℂ}
-- given
  (h₀ : LaplaceConvergent f s)
  (h₁ : s.re ≤ w.re) :
-- imply
  LaplaceConvergent f w := by
-- proof
  unfold LaplaceConvergent at h₀ ⊢
  have hmeas : AEStronglyMeasurable
    (fun t : ℝ => (Complex.exp <| -(w - s) * (t : ℂ)))
    (volume.restrict (Set.Ioi 0)) := by
    fun_prop
  have hbound : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))),
    ‖(Complex.exp <| -(w - s) * (t : ℂ))‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with (t : ℝ) ht
    rw [Set.mem_Ioi] at ht
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-(w - s) * (t : ℂ)).re = (s.re - w.re) * t := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [h₁]) (le_of_lt ht)
  have hbase : Integrable
    (fun t : ℝ => (Complex.exp <| -(w - s) * (t : ℂ)) •
      ((Complex.exp <| -s * (t : ℂ)) • f t))
    (volume.restrict (Set.Ioi 0)) :=
    Integrable.bdd_smul h₀ 1 hmeas hbound
  refine hbase.congr (Filter.Eventually.of_forall fun t : ℝ => ?_)
  change (Complex.exp <| -(w - s) * (t : ℂ)) •
    ((Complex.exp <| -s * (t : ℂ)) • f t) =
    Complex.exp (-w * (t : ℂ)) • f t
  have hexp : -(w - s) * (t : ℂ) + -s * (t : ℂ) = -w * (t : ℂ) := by
    ring
  rw [smul_smul, ← Complex.exp_add, hexp]

/--
[LaplaceConvergent.exp_smul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma exp_smul_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ} :
-- imply
  LaplaceConvergent (fun t => (Complex.exp <| a * (t : ℂ)) • f t) s ↔
    LaplaceConvergent f (s - a) := by
-- proof
  unfold LaplaceConvergent
  refine integrableOn_congr_fun (fun t _ => ?_) measurableSet_Ioi
  change (Complex.exp <| -s * (t : ℂ)) • ((Complex.exp <| a * (t : ℂ)) • f t) =
    Complex.exp (-(s - a) * (t : ℂ)) • f t
  have hexp : -s * (t : ℂ) + a * (t : ℂ) = -(s - a) * (t : ℂ) := by
    ring
  rw [smul_smul, ← Complex.exp_add, hexp]

/--
[laplace_exp_smul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma laplace_exp_smul_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ} :
-- imply
  laplace (fun t => (Complex.exp <| a * (t : ℂ)) • f t) s =
    laplace f (s - a) := by
-- proof
  unfold laplace
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  change (Complex.exp <| -s * (t : ℂ)) • ((Complex.exp <| a * (t : ℂ)) • f t) =
    Complex.exp (-(s - a) * (t : ℂ)) • f t
  have hexp : -s * (t : ℂ) + a * (t : ℂ) = -(s - a) * (t : ℂ) := by
    ring
  rw [smul_smul, ← Complex.exp_add, hexp]

/--
[hasLaplace_exp_smul_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_exp_smul_iff_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ}
  {v : E} :
-- imply
  HasLaplace (fun t => (Complex.exp <| a * (t : ℂ)) • f t) s v ↔
    HasLaplace f (s - a) v := by
-- proof
  unfold HasLaplace
  rw [exp_smul_path, laplace_exp_smul_path]

/--
[hasLaplace_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/LaplaceTransform/BasicProperties.lean)
-/
@[path]
private lemma hasLaplace_one_path
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℂ}
-- given
  (h : s.re > 0) :
-- imply
  HasLaplace (fun _ : ℝ => (1 : ℂ)) s s⁻¹ := by
-- proof
  refine ⟨?_, ?_⟩
  ·
    unfold LaplaceConvergent
    simp only [smul_eq_mul, mul_one]
    exact integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa using h) 0
  ·
    unfold laplace
    simp only [smul_eq_mul, mul_one]
    rw [integral_exp_mul_complex_Ioi (a := -s) (by simpa using h) 0]
    simp [div_eq_mul_inv]


public abbrev LaplaceConvergent.const_smul
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s c : ℂ}
-- given
  (hf : LaplaceConvergent f s) :
-- imply
  LaplaceConvergent (fun t => c • f t) s :=
-- proof
  main hf

public abbrev hasLaplace_zero
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℂ} :
-- imply
  HasLaplace (fun _ : ℝ => (0 : E)) s 0 :=
-- proof
  hasLaplace_zero_path

public abbrev hasLaplace_add
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℝ → E}
  {s : ℂ}
-- given
  (hf : LaplaceConvergent f s)
  (hg : LaplaceConvergent g s) :
-- imply
  HasLaplace (f + g) s (laplace f s + laplace g s) :=
-- proof
  hasLaplace_add_path hf hg

public abbrev hasLaplace_sub
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : ℝ → E}
  {s : ℂ}
-- given
  (hf : LaplaceConvergent f s)
  (hg : LaplaceConvergent g s) :
-- imply
  HasLaplace (f - g) s (laplace f s - laplace g s) :=
-- proof
  hasLaplace_sub_path hf hg

public abbrev hasLaplace_const_smul
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s c : ℂ}
-- given
  (hf : LaplaceConvergent f s) :
-- imply
  HasLaplace (fun t => c • f t) s (c • laplace f s) :=
-- proof
  hasLaplace_const_smul_path hf

public abbrev LaplaceConvergent.mono_re
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s w : ℂ}
-- given
  (hf : LaplaceConvergent f s)
  (hsw : s.re ≤ w.re) :
-- imply
  LaplaceConvergent f w :=
-- proof
  mono_re_path hf hsw

public abbrev LaplaceConvergent.exp_smul
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ} :
-- imply
  LaplaceConvergent (fun t => Complex.exp (a * (t : ℂ)) • f t) s ↔
    LaplaceConvergent f (s - a) :=
-- proof
  exp_smul_path

public abbrev laplace_exp_smul
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ} :
-- imply
  laplace (fun t => Complex.exp (a * (t : ℂ)) • f t) s =
    laplace f (s - a) :=
-- proof
  laplace_exp_smul_path

public abbrev hasLaplace_exp_smul_iff
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E}
  {s a : ℂ}
  {v : E} :
-- imply
  HasLaplace (fun t => Complex.exp (a * (t : ℂ)) • f t) s v ↔
    HasLaplace f (s - a) v :=
-- proof
  hasLaplace_exp_smul_iff_path

public abbrev hasLaplace_one
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s : ℂ}
-- given
  (hs : 0 < s.re) :
-- imply
  HasLaplace (fun _ : ℝ => (1 : ℂ)) s s⁻¹ :=
-- proof
  hasLaplace_one_path (E := E) hs


-- created on 2026-10-20
-- updated on 2026-12-17
