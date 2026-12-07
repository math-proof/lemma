module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin


/--
[rothMvHasse_smul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
-- given
  (i : RothMvIndex m) (c : R) (P : MvPolynomial (Fin m) R) :
-- imply
  rothMvHasse i (c • P) = c • rothMvHasse i P := by
-- proof
  ext k
  simp only [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex,
    MvPolynomial.coeff_smul, smul_eq_mul]
  ring


-- created on 2026-10-21
-- updated on 2026-12-07
