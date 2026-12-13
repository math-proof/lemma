module
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.SpecialFunctions.DickmanDeBruijn


public abbrev Real.IsDickmanDeBruijn.eq_zero_of_neg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u < 0) :
-- imply
  ρ u = 0 :=
-- proof
  h.1 u hu

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma main
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u < 0) :
-- imply
  ρ u = 0 :=
-- proof
  Real.IsDickmanDeBruijn.eq_zero_of_neg_eq_lemma h hu


public abbrev Real.IsDickmanDeBruijn.mapsTo_Ici_Icc_eq_lemma
  {ρ : ℝ → ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ) :
-- imply
  Set.MapsTo ρ (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
-- proof
  h.2.1

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma mapsTo_Ici_Icc_eq_lemma
  {ρ : ℝ → ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ) :
-- imply
  Set.MapsTo ρ (Set.Ici (0 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
-- proof
  Real.IsDickmanDeBruijn.mapsTo_Ici_Icc_eq_lemma h


public abbrev Real.IsDickmanDeBruijn.continuousOn_Ici_eq_lemma
  {ρ : ℝ → ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ) :
-- imply
  ContinuousOn ρ (Set.Ici (0 : ℝ)) :=
-- proof
  h.2.2.1

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma continuousOn_Ici_eq_lemma
  {ρ : ℝ → ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ) :
-- imply
  ContinuousOn ρ (Set.Ici (0 : ℝ)) :=
-- proof
  Real.IsDickmanDeBruijn.continuousOn_Ici_eq_lemma h


public abbrev Real.IsDickmanDeBruijn.eq_one_of_mem_Icc_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  ρ u = 1 :=
-- proof
  h.2.2.2.1 u hu

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma eq_one_of_mem_Icc_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ∈ Set.Icc (0 : ℝ) 1) :
-- imply
  ρ u = 1 :=
-- proof
  Real.IsDickmanDeBruijn.eq_one_of_mem_Icc_eq_lemma h hu


public abbrev Real.IsDickmanDeBruijn.eq_one_of_nonneg_of_le_one_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (h0 : u ≥ 0)
  (h1 : u ≤ 1) :
-- imply
  ρ u = 1 :=
-- proof
  Real.IsDickmanDeBruijn.eq_one_of_mem_Icc_eq_lemma h ⟨h0, h1⟩

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma eq_one_of_nonneg_of_le_one_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (h0 : u ≥ 0)
  (h1 : u ≤ 1) :
-- imply
  ρ u = 1 :=
-- proof
  Real.IsDickmanDeBruijn.eq_one_of_nonneg_of_le_one_eq_lemma h h0 h1


public abbrev Real.IsDickmanDeBruijn.differentiableAt_of_one_lt_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u > 1) :
-- imply
  DifferentiableAt ℝ ρ u :=
-- proof
  (h.2.2.2.2 u hu).1

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma differentiableAt_of_one_lt_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u > 1) :
-- imply
  DifferentiableAt ℝ ρ u :=
-- proof
  (h.2.2.2.2 u hu).1


public abbrev Real.IsDickmanDeBruijn.delay_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u > 1) :
-- imply
  u * deriv ρ u + ρ (u - 1) = 0 :=
-- proof
  (h.2.2.2.2 u hu).2

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma delay_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u > 1) :
-- imply
  u * deriv ρ u + ρ (u - 1) = 0 :=
-- proof
  (h.2.2.2.2 u hu).2


public abbrev Real.IsDickmanDeBruijn.nonneg_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ≥ 0 :=
-- proof
  (h.2.1 hu).1

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma nonneg_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ≥ 0 :=
-- proof
  (h.2.1 hu).1


public abbrev Real.IsDickmanDeBruijn.le_one_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ≤ 1 :=
-- proof
  (h.2.1 hu).2

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma le_one_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ≤ 1 :=
-- proof
  (h.2.1 hu).2


public abbrev Real.IsDickmanDeBruijn.mem_Icc_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ∈ Set.Icc (0 : ℝ) 1 :=
-- proof
  h.2.1 hu

/--
[DickmanDeBruijn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/DickmanDeBruijn.lean)
-/
@[path]
private lemma mem_Icc_of_nonneg_eq_lemma
  {ρ : ℝ → ℝ}
  {u : ℝ}
-- given
  (h : Real.IsDickmanDeBruijn ρ)
  (hu : u ≥ 0) :
-- imply
  ρ u ∈ Set.Icc (0 : ℝ) 1 :=
-- proof
  h.2.1 hu


-- created on 2026-10-11
-- updated on 2026-12-14
