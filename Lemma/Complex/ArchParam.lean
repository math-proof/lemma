module
public import Initialize.Tactic.Attr.Basic
public import Def.LanglandsTunnell_ArchEpsilon
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Complex LanglandsTunnell


public noncomputable def LanglandsTunnell.RealArchParam.archFactor (P : RealArchParam) (s : ℂ) : ℂ :=
  (P.gammaR.map fun μ => Gammaℝ (s + μ)).prod * (P.gammaC.map fun ν => Gammaℂ (s + ν)).prod

public def LanglandsTunnell.RealArchParam.centralExponent : RealArchParam → ℂ
  | principal u₁ _ u₂ _ => u₁ + u₂
  | discrete u _ _ => 2 * u

public def LanglandsTunnell.RealArchParam.centralSign : RealArchParam → ZMod 2
  | principal _ a₁ _ a₂ => a₁ + a₂
  | discrete _ k _ => (k : ZMod 2) + 1

public def LanglandsTunnell.RealArchParam.oddArtin : RealArchParam := .principal 0 0 0 1

public noncomputable def LanglandsTunnell.ComplexArchParam.archFactor (P : ComplexArchParam) (s : ℂ) : ℂ :=
  (P.gammaC.map fun ν => Gammaℂ (s + ν)).prod

public def LanglandsTunnell.ComplexArchParam.centralExponent (P : ComplexArchParam) : ℂ := P.u₁ + P.u₂

public def LanglandsTunnell.ComplexArchParam.centralTwist (P : ComplexArchParam) : ℤ := P.k₁ + P.k₂

public def LanglandsTunnell.ComplexArchParam.trivialArtin : ComplexArchParam := ⟨0, 0, 0, 0⟩


@[path]
private lemma main :
-- imply
  signShift 0 = 0 := by
-- proof
  simp [signShift]

@[simp] public abbrev LanglandsTunnell.signShift_zero := @main


@[path]
private lemma signShift_one_eq :
-- imply
  signShift 1 = 1 := by
-- proof
  simp [signShift]

@[simp] public abbrev LanglandsTunnell.signShift_one := @signShift_one_eq


@[path]
private lemma real_twist_zero
-- given
  (P : RealArchParam) :
-- imply
  P.twist 0 0 = P := by
-- proof
  cases P <;> simp [RealArchParam.twist]

@[simp] public abbrev LanglandsTunnell.RealArchParam.twist_zero := @real_twist_zero


@[path]
private lemma real_twist_twist
-- given
  (P : RealArchParam)
  (u u' : ℂ)
  (a a' : ZMod 2) :
-- imply
  (P.twist u a).twist u' a' = P.twist (u + u') (a + a') := by
-- proof
  cases P <;> simp [RealArchParam.twist, add_assoc]

public abbrev LanglandsTunnell.RealArchParam.twist_twist := @real_twist_twist


@[path]
private lemma real_dual_dual
-- given
  (P : RealArchParam) :
-- imply
  P.dual.dual = P := by
-- proof
  cases P <;> simp [RealArchParam.dual]

@[simp] public abbrev LanglandsTunnell.RealArchParam.dual_dual := @real_dual_dual


@[path]
private lemma real_gammaC_twist
-- given
  (P : RealArchParam)
  (u : ℂ)
  (a : ZMod 2) :
-- imply
  (P.twist u a).gammaC = P.gammaC.map (· + u) := by
-- proof
  cases P <;> simp [RealArchParam.twist, RealArchParam.gammaC, add_right_comm]

public abbrev LanglandsTunnell.RealArchParam.gammaC_twist := @real_gammaC_twist


@[path]
private lemma real_gammaR_twist_zero
-- given
  (P : RealArchParam)
  (u : ℂ) :
-- imply
  (P.twist u 0).gammaR = P.gammaR.map (· + u) := by
-- proof
  cases P <;> simp [RealArchParam.twist, RealArchParam.gammaR, add_right_comm]

public abbrev LanglandsTunnell.RealArchParam.gammaR_twist_zero :=
  @real_gammaR_twist_zero


@[path]
private lemma complex_twist_zero
-- given
  (P : ComplexArchParam) :
-- imply
  P.twist 0 0 = P := by
-- proof
  simp [ComplexArchParam.twist]

@[simp] public abbrev LanglandsTunnell.ComplexArchParam.twist_zero :=
  @complex_twist_zero


@[path]
private lemma complex_twist_twist
-- given
  (P : ComplexArchParam)
  (u u' : ℂ)
  (k k' : ℤ) :
-- imply
  (P.twist u k).twist u' k' = P.twist (u + u') (k + k') := by
-- proof
  simp [ComplexArchParam.twist, add_assoc]

public abbrev LanglandsTunnell.ComplexArchParam.twist_twist := @complex_twist_twist


@[path]
private lemma complex_dual_dual
-- given
  (P : ComplexArchParam) :
-- imply
  P.dual.dual = P := by
-- proof
  simp [ComplexArchParam.dual]

@[simp] public abbrev LanglandsTunnell.ComplexArchParam.dual_dual :=
  @complex_dual_dual


@[path]
private lemma complex_gammaC_dual
-- given
  (P : ComplexArchParam) :
-- imply
  P.dual.gammaC =
    {-P.u₁ + (P.k₁.natAbs : ℂ) / 2, -P.u₂ + (P.k₂.natAbs : ℂ) / 2} := by
-- proof
  simp [ComplexArchParam.dual, ComplexArchParam.gammaC]

public abbrev LanglandsTunnell.ComplexArchParam.gammaC_dual := @complex_gammaC_dual


@[path]
private lemma complex_gammaC_twist_zero
-- given
  (P : ComplexArchParam)
  (u : ℂ) :
-- imply
  (P.twist u 0).gammaC = P.gammaC.map (· + u) := by
-- proof
  simp [ComplexArchParam.twist, ComplexArchParam.gammaC, add_right_comm]

public abbrev LanglandsTunnell.ComplexArchParam.gammaC_twist_zero :=
  @complex_gammaC_twist_zero


@[path]
private lemma real_gammaR_oddArtin :
-- imply
  RealArchParam.oddArtin.gammaR = {0, 1} := by
-- proof
  simp [RealArchParam.oddArtin, RealArchParam.gammaR]

public abbrev LanglandsTunnell.RealArchParam.gammaR_oddArtin := @real_gammaR_oddArtin


@[path]
private lemma complex_gammaC_trivialArtin :
-- imply
  ComplexArchParam.trivialArtin.gammaC = {0, 0} := by
-- proof
  simp [ComplexArchParam.trivialArtin, ComplexArchParam.gammaC]

public abbrev LanglandsTunnell.ComplexArchParam.gammaC_trivialArtin :=
  @complex_gammaC_trivialArtin


@[path]
private lemma real_archFactor_oddArtin
-- given
  (s : ℂ) :
-- imply
  RealArchParam.oddArtin.archFactor s = Gammaℂ s := by
-- proof
  simp [RealArchParam.oddArtin, RealArchParam.archFactor, RealArchParam.gammaR,
    RealArchParam.gammaC, Gammaℝ_mul_Gammaℝ_add_one]

public abbrev LanglandsTunnell.RealArchParam.archFactor_oddArtin :=
  @real_archFactor_oddArtin


@[path]
private lemma complex_archFactor_trivialArtin
-- given
  (s : ℂ) :
-- imply
  ComplexArchParam.trivialArtin.archFactor s = Gammaℂ s * Gammaℂ s := by
-- proof
  simp [ComplexArchParam.trivialArtin, ComplexArchParam.archFactor, ComplexArchParam.gammaC]

public abbrev LanglandsTunnell.ComplexArchParam.archFactor_trivialArtin :=
  @complex_archFactor_trivialArtin


-- created on 2026-11-29
-- updated on 2026-12-14
