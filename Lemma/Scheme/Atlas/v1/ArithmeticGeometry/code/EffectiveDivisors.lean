module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.EffectiveDivisors


public abbrev CurveDivisor.isEffective_iff_nonneg
  {D : CurveDivisor C} :
-- imply
  D.IsEffective ↔ D ≥ 0 := by
-- proof
  rw [CurveDivisor.IsEffective]
  simp only [ge_iff_le, Finsupp.le_def]
  simp

/--
[isEffective_iff_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma main
  {D : CurveDivisor C} :
-- imply
  D.IsEffective ↔ D ≥ 0 :=
-- proof
  CurveDivisor.isEffective_iff_nonneg

public abbrev CurveDivisor.le_iff_isEffective_sub
  {D₁ D₂ : CurveDivisor C} :
-- imply
  D₁ ≤ D₂ ↔ (D₂ - D₁).IsEffective := by
-- proof
  rw [CurveDivisor.isEffective_iff_nonneg]
  simp only [ge_iff_le, sub_nonneg]

/--
[le_iff_isEffective_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma le_iff_isEffective_sub
  {D₁ D₂ : CurveDivisor C} :
-- imply
  D₁ ≤ D₂ ↔ (D₂ - D₁).IsEffective :=
-- proof
  CurveDivisor.le_iff_isEffective_sub

public abbrev CurveDivisor.IsEffective.add
  {D₁ D₂ : CurveDivisor C}
-- given
  (h₀ : D₁.IsEffective)
  (h₁ : D₂.IsEffective) :
-- imply
  (D₁ + D₂).IsEffective := by
-- proof
  intro P
  simp only [Finsupp.coe_add, Pi.add_apply]
  linarith [h₀ P, h₁ P]

/--
[IsEffective.add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma isEffective_add
  {D₁ D₂ : CurveDivisor C}
-- given
  (h₀ : D₁.IsEffective)
  (h₁ : D₂.IsEffective) :
-- imply
  (D₁ + D₂).IsEffective :=
-- proof
  CurveDivisor.IsEffective.add h₀ h₁

public abbrev CurveDivisor.positivePart_apply
  {D : CurveDivisor C}
  {P : C} :
-- imply
  D.positivePart P = max (D P) 0 := by
-- proof
  simp [CurveDivisor.positivePart, Finsupp.mapRange_apply]

/--
[positivePart_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma positivePart_apply
  {D : CurveDivisor C}
  {P : C} :
-- imply
  D.positivePart P = max (D P) 0 :=
-- proof
  CurveDivisor.positivePart_apply

public abbrev CurveDivisor.negativePart_apply
  {D : CurveDivisor C}
  {P : C} :
-- imply
  D.negativePart P = max (-D P) 0 := by
-- proof
  simp [CurveDivisor.negativePart, Finsupp.mapRange_apply]

/--
[negativePart_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma negativePart_apply
  {D : CurveDivisor C}
  {P : C} :
-- imply
  D.negativePart P = max (-D P) 0 :=
-- proof
  CurveDivisor.negativePart_apply

public abbrev CurveDivisor.positivePart_isEffective
  {D : CurveDivisor C} :
-- imply
  D.positivePart.IsEffective := by
-- proof
  intro P
  simp [CurveDivisor.positivePart, Finsupp.mapRange_apply]

/--
[positivePart_isEffective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma positivePart_isEffective
  {D : CurveDivisor C} :
-- imply
  D.positivePart.IsEffective :=
-- proof
  CurveDivisor.positivePart_isEffective

public abbrev CurveDivisor.decomposition
  {D : CurveDivisor C} :
-- imply
  D = D.positivePart - D.negativePart := by
-- proof
  ext P
  simp only [CurveDivisor.positivePart_apply, CurveDivisor.negativePart_apply,
    Finsupp.coe_sub, Pi.sub_apply]
  omega

/--
[decomposition](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EffectiveDivisors.lean)
-/
@[path]
private lemma decomposition
  {D : CurveDivisor C} :
-- imply
  D = D.positivePart - D.negativePart :=
-- proof
  CurveDivisor.decomposition


-- created on 2026-10-23
-- updated on 2026-12-13
