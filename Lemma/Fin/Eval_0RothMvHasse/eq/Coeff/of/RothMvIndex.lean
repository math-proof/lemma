module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
[rothMvHasse_eval_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
-- given
  (P : MvPolynomial (Fin m) R) (i : RothMvIndex m) :
-- imply
  MvPolynomial.eval (0 : Fin m → R) (rothMvHasse i P) = P.coeff i := by
-- proof
  rw [MvPolynomial.eval_zero]
  change (rothMvHasse i P).coeff 0 = P.coeff i
  rw [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex]
  simp


-- created on 2026-10-21
-- updated on 2026-12-07
