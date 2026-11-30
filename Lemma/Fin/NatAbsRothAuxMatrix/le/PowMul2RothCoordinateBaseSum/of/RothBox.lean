module
public import Mathlib
public import Lemma.Fin.RothPolyL1_RothAuxTerm.le.PowMul2RothCoordinateBaseSum.of.RothBox
public import Lemma.Polynomial.NatAbsCoeff.le.RothPolyL1
open MathlibExt.NumberTheory.RothAuxiliary Fin Polynomial
public section


/--
[rothAuxMatrix_entry_natAbs_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {α : ℝ}
  {r : Fin m → ℕ}
  {γ : ℝ}
-- given
  (u : RothLowIndex r γ × Fin (rothIntegralPolynomial α).natDegree)
  (j : RothBox r) :
-- imply
  ((rothAuxMatrix α r γ u j).natAbs : ℝ) ≤
    ((2 * rothCoordinateBase α) ^ (∑ h, r h) : ℕ) := by
-- proof
  exact_mod_cast
    (NatAbsCoeff.le.RothPolyL1 (rothAuxTerm α u.1.1 j) u.2).trans
      (RothPolyL1_RothAuxTerm.le.PowMul2RothCoordinateBaseSum.of.RothBox α u.1.1 j)


-- created on 2026-10-21
