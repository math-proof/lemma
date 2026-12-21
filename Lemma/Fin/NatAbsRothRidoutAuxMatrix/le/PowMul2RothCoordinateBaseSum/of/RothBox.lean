module
public import Mathlib
public import Lemma.Fin.NatAbsRothAuxMatrix.le.PowMul2RothCoordinateBaseSum.of.RothBox
public import Lemma.Vector.RothRidoutAuxMatrix.eq.RothAuxMatrix.RothBox.RothLowIndex
public import Lemma.Vector.RothRidoutAuxMatrix.eq.IteEq_1_10.RothBox.RothLowIndex
public import Lemma.Vector.RothRidoutAuxMatrix.eq.IteEq_RothRidoutBoxComplement_1_10.RothBox.RothLowIndex
public import Lemma.Real.RothCoordinateBase.Gt_0
open MathlibExt.NumberTheory.RothAuxiliary Fin Real Vector
public section


/--
[rothRidoutAuxMatrix_entry_natAbs_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  (α : ℝ)
  {m : ℕ}
  (r : Fin m → ℕ)
  (γ : ℝ)
-- given
  (u : RothLowIndex r γ × Fin ((rothIntegralPolynomial α).natDegree + 2))
  (j : RothBox r) :
-- imply
  ((rothRidoutAuxMatrix α r γ u j).natAbs : ℝ) ≤
    ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
-- proof
  let H := (2 * rothCoordinateBase α) ^ (∑ h, r h)
  have hHnat : 1 ≤ H := by
    apply one_le_pow₀
    have hB := RothCoordinateBase.Gt_0 α
    omega
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hHnat
  obtain ⟨i, u⟩ := u
  refine Fin.lastCases ?_ (fun v ↦ ?_) u
  ·
    rw [RothRidoutAuxMatrix.eq.IteEq_RothRidoutBoxComplement_1_10.RothBox.RothLowIndex]
    split_ifs <;> simp_all [H]
  ·
    refine Fin.lastCases ?_ (fun k ↦ ?_) v
    ·
      rw [RothRidoutAuxMatrix.eq.IteEq_1_10.RothBox.RothLowIndex]
      split_ifs <;> simp_all [H]
    ·
      rw [RothRidoutAuxMatrix.eq.RothAuxMatrix.RothBox.RothLowIndex]
      exact NatAbsRothAuxMatrix.le.PowMul2RothCoordinateBase_Sum.RothBox α r γ (i, k) j


-- created on 2026-10-21
