module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Matrix.RothMvL1Det.le.MulFactorial_Pow.All_LeRothMvL1
public import Lemma.MvPolynomial.RothMvL1RothMvHasse.le.MulPow2_RothMvL1.RothMvIndex.MvPolynomialFin_Int
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
[rothHasseDet_l1_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m k : ℕ}
  {P : MvPolynomial (Fin m) ℤ}
  {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBound P r)
  (u v : Fin k → RothMvIndex m) :
-- imply
  rothMvL1 (rothHasseDet P u v) ≤
    k.factorial * (2 ^ (∑ h : Fin m, r[h]) * rothMvL1 P) ^ k := by
-- proof
  apply Matrix.RothMvL1Det.le.MulFactorial_Pow.All_LeRothMvL1
  intro s t
  exact MvPolynomial.RothMvL1RothMvHasse.le.MulPow2_RothMvL1.RothMvIndex.MvPolynomialFin_Int (u[s] + v[t]) hP


-- created on 2026-10-21
-- updated on 2026-12-07
