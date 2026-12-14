module
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.ProbMeasuresRd
open MeasureTheory MeasurableSpace Set


public abbrev MeasureTheory.Real.isCountablySpanning_range_Iic :
-- imply
  IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
-- proof
  by
    refine ⟨fun n => Iic (n : ℝ), fun n => mem_range.mpr ⟨n, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact ⟨⌈x⌉₊, Nat.le_ceil x⟩

/--
[Real.isCountablySpanning_range_Iic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma main :
-- imply
  IsCountablySpanning (range (Iic : ℝ → Set ℝ)) :=
-- proof
  Real.isCountablySpanning_range_Iic


public abbrev MeasureTheory.Real.generateFrom_range_Iic :
-- imply
  generateFrom (range (Iic : ℝ → Set ℝ)) = (inferInstance : MeasurableSpace ℝ) :=
-- proof
  (borel_eq_generateFrom_Iic ℝ).symm.trans BorelSpace.measurable_eq.symm

/--
[Real.generateFrom_range_Iic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma real_generateFrom_range_Iic_path :
-- imply
  generateFrom (range (Iic : ℝ → Set ℝ)) = (inferInstance : MeasurableSpace ℝ) :=
-- proof
  Real.generateFrom_range_Iic


public abbrev MeasureTheory.isPiSystem_piIic
  {d : ℕ} :
-- imply
  IsPiSystem (univ.pi '' univ.pi (fun _ : Fin d => range (Iic : ℝ → Set ℝ))) :=
-- proof
  IsPiSystem.pi fun _ => isPiSystem_Iic

/--
[isPiSystem_piIic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma isPiSystem_piIic_path
  {d : ℕ} :
-- imply
  IsPiSystem (univ.pi '' univ.pi (fun _ : Fin d => range (Iic : ℝ → Set ℝ))) :=
-- proof
  isPiSystem_piIic (d := d)


public abbrev MeasureTheory.generateFrom_piIic
  {d : ℕ} :
-- imply
  generateFrom (univ.pi '' univ.pi (fun _ : Fin d => range (Iic : ℝ → Set ℝ))) = (inferInstance : MeasurableSpace (Fin d → ℝ)) :=
-- proof
  generateFrom_eq_pi
    (fun _ => Real.generateFrom_range_Iic)
    (fun _ => Real.isCountablySpanning_range_Iic)

/--
[generateFrom_piIic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma generateFrom_piIic_path
  {d : ℕ} :
-- imply
  generateFrom (univ.pi '' univ.pi (fun _ : Fin d => range (Iic : ℝ → Set ℝ))) = (inferInstance : MeasurableSpace (Fin d → ℝ)) :=
-- proof
  generateFrom_piIic (d := d)


public abbrev MeasureTheory.ProbabilityMeasure.ext_of_Iic
  {d : ℕ}
  {μ ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
-- given
  (h : ∀ a : Fin d → ℝ, μ (Iic a) = ν (Iic a)) :
-- imply
  μ = ν := by
-- proof
  apply ext_of_generate_finite
    (univ.pi '' univ.pi (fun _ : Fin d => range (Iic : ℝ → Set ℝ)))
  ·
    exact (generateFrom_piIic (d := d)).symm
  ·
    exact isPiSystem_piIic (d := d)
  ·
    intro s hs
    obtain ⟨f, hf, rfl⟩ := hs
    choose a ha using fun i => hf i (Set.mem_univ i)
    have : univ.pi f = Iic a := by
      ext x; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, Pi.le_def]
      exact forall_congr' fun i => by rw [← ha i]; simp [Set.mem_Iic]
    rw [this]; exact h a
  ·
    simp [measure_univ]

/--
[ProbabilityMeasure.ext_of_Iic](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma probabilityMeasure_ext_of_Iic_path
  {d : ℕ}
  {μ ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
-- given
  (h : ∀ a : Fin d → ℝ, μ (Iic a) = ν (Iic a)) :
-- imply
  μ = ν :=
-- proof
  ProbabilityMeasure.ext_of_Iic (d := d) (μ := μ) (ν := ν) h


public abbrev MeasureTheory.isPiSystem_C_Ioc_pi :
-- imply
  IsPiSystem C_Ioc_pi := by
-- proof
  have := isPiSystem_Ioc_mem (univ : Set ℝ) univ
  simp only [mem_univ, true_and] at this; exact this

/--
[isPiSystem_C_Ioc_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma isPiSystem_C_Ioc_pi_path :
-- imply
  IsPiSystem C_Ioc_pi :=
-- proof
  isPiSystem_C_Ioc_pi


public abbrev MeasureTheory.generateFrom_C_Ioc_pi :
-- imply
  generateFrom C_Ioc_pi = (inferInstance : MeasurableSpace ℝ) := by
-- proof
  rw [show (inferInstance : MeasurableSpace ℝ) = borel ℝ from BorelSpace.measurable_eq]
  exact (borel_eq_generateFrom_Ioc ℝ).symm

/--
[generateFrom_C_Ioc_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma generateFrom_C_Ioc_pi_path :
-- imply
  generateFrom C_Ioc_pi = (inferInstance : MeasurableSpace ℝ) :=
-- proof
  generateFrom_C_Ioc_pi


public abbrev MeasureTheory.isCountablySpanning_C_Ioc_pi :
-- imply
  IsCountablySpanning C_Ioc_pi := by
-- proof
  refine ⟨fun n => Ioc (-(n : ℝ) - 1) (n + 1), ?_, ?_⟩
  ·
    intro n
    exact ⟨-(n : ℝ) - 1, n + 1, by linarith, rfl⟩
  ·
    ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (|x|)
    exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/--
[isCountablySpanning_C_Ioc_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ProbMeasuresRd.lean)
-/
@[path]
private lemma isCountablySpanning_C_Ioc_pi_path :
-- imply
  IsCountablySpanning C_Ioc_pi :=
-- proof
  isCountablySpanning_C_Ioc_pi


-- created on 2026-10-23
-- updated on 2026-12-14
