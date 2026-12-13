module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Lemma.Fin.AddMul_RothMvWeightMul_RothMvWeight_RothRidoutComplement.eq.Sum_AddDivMulDivMul_Sub.of.All_Le.RothMvIndex
public import Lemma.Real.RpowDivMul.le.PowRpow.of.Le_Pow.Ge_0.Gt_0.Gt_0.Gt_0
open MathlibExt.NumberTheory.RothAuxiliary Real Fin


public abbrev roth_ridout_weighted_sum_eq
  {m : ℕ}
  {r : Fin m → ℕ}
  {k : RothMvIndex m}
-- given
  (μ ν : ℝ)
  (hk : ∀ h : Fin m, k h ≤ r[h.1]) :
-- imply
  μ * rothMvWeight r k + ν * rothMvWeight r (rothRidoutComplement r k) =
    ∑ h, (μ * (k h : ℝ) / r[h.1] + ν * ((r[h.1] - k h : ℕ) : ℝ) / r[h.1]) :=
-- proof
  AddMul_RothMvWeightMul_RothMvWeight_RothRidoutComplement.eq.Sum_AddDivMulDivMul_Sub.of.All_Le.RothMvIndex
    (r := r) (k := k) hk μ ν


/--
[roth_ridout_rpow_weight_le_den_prod](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {Q μ ν : ℝ}
  {q : Fin m → ℚ}
  {r : Fin m → ℕ}
  {k : RothMvIndex m}
-- given
  (hQ : Q > 0)
  (hr : ∀ h : Fin m, r[h.1] > 0)
  (hμ : μ ≥ 0)
  (hν : ν ≥ 0)
  (hpower : ∀ h : Fin m, Q ≤ (q[h.1].den : ℝ) ^ r[h.1])
  (hk : ∀ h : Fin m, k h ≤ r[h.1]) :
-- imply
  Real.rpow Q (μ * rothMvWeight r k + ν * rothMvWeight r (rothRidoutComplement r k)) ≤
    ∏ h, Real.rpow (q[h.1].den : ℝ) μ ^ k h * Real.rpow (q[h.1].den : ℝ) ν ^ (r[h.1] - k h) := by
-- proof
  rw [AddMul_RothMvWeightMul_RothMvWeight_RothRidoutComplement.eq.Sum_AddDivMulDivMul_Sub.of.All_Le.RothMvIndex (r := r) (k := k) hk μ ν]
  let f (h : Fin m) : ℝ := μ * (k h : ℝ) / r[h.1] + ν * ((r[h.1] - k h : ℕ) : ℝ) / r[h.1]
  change Real.rpow Q (∑ h, f h) ≤ _
  have hsum : Real.rpow Q (∑ h, f h) = ∏ h, Real.rpow Q (f h) := by
    simpa [f] using Real.rpow_sum_of_pos hQ f Finset.univ
  rw [hsum]
  apply Finset.prod_le_prod₀
  ·
    intro h _
    exact Real.rpow_nonneg hQ.le _
  ·
    intro h _
    have hleft := RpowDivMul.le.PowRpow.of.Le_Pow.Ge_0.Gt_0.Gt_0.Gt_0
      Q (q[h.1].den) μ r[h.1] (k h) hQ (by positivity) (hr h) hμ (hpower h)
    have hright := RpowDivMul.le.PowRpow.of.Le_Pow.Ge_0.Gt_0.Gt_0.Gt_0
      Q (q[h.1].den) ν r[h.1] (r[h.1] - k h) hQ (by positivity) (hr h) hν (hpower h)
    calc
      _ = Real.rpow Q (μ * (k h : ℝ) / r[h.1]) * Real.rpow Q (ν * ((r[h.1] - k h : ℕ) : ℝ) / r[h.1]) :=
        Real.rpow_add hQ _ _
      _ ≤ Real.rpow (q[h.1].den : ℝ) μ ^ k h * Real.rpow (q[h.1].den : ℝ) ν ^ (r[h.1] - k h) :=
        mul_le_mul hleft hright (Real.rpow_nonneg hQ.le _)
          (pow_nonneg (Real.rpow_nonneg (by positivity) _) _)


-- created on 2026-10-21
-- updated on 2026-12-13
