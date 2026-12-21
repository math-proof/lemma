module
public import Lemma.Fin.RothDegreeBoundSMul
public import Lemma.MvPolynomial.RothDegreeBound_Fun_MulCard.All_RothDegreeBound
public import Lemma.MvPolynomial.RothDegreeBoundSum.All_RothDegreeBound
public import Syntax.LinearAlgebra.Matrix.Pow
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary Fin MvPolynomial


@[path]
private lemma main
  {m k : ℕ}
  {M : MvPolynomial (Fin m) ℤ ^ [k, k]}
  {r : Fin m → ℕ}
-- given
  (h_M : ∀ s t, rothDegreeBound (M s t) r) :
-- imply
  rothDegreeBound M.det (fun h ↦ k * r[h]) := by
-- proof
  classical
  rw [Matrix.det_apply]
  apply RothDegreeBoundSum.All_RothDegreeBound (s := Finset.univ)
  intro σ _
  apply RothDegreeBoundSMul
  simpa [GetElem.getElem, Fin.eta] using
    RothDegreeBound_Fun_MulCard.All_RothDegreeBound (s := Finset.univ)
      (fun t _ ↦ h_M (σ t) t)


-- created on 2026-10-21
-- updated on 2026-11-29
