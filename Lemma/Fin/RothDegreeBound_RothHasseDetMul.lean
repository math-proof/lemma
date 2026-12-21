module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.Matrix.RothDegreeBoundDet_Fun_Mul.All_RothDegreeBound
public import Lemma.MvPolynomial.RothDegreeBoundOverRothMvHasse.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin Matrix MvPolynomial


/--
[rothHasseDet_degreeBound](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m k : ℕ} {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBound P r)
  (u v : Fin k → RothMvIndex m) :
-- imply
  rothDegreeBound (rothHasseDet P u v) (fun h ↦ k * r[h]) := by
-- proof
  apply RothDegreeBoundDet_Fun_Mul.All_RothDegreeBound
  intro s t
  apply RothDegreeBoundOverRothMvHasse.RothMvIndex hP (u[s] + v[t])


-- created on 2026-10-21
-- updated on 2026-12-07
