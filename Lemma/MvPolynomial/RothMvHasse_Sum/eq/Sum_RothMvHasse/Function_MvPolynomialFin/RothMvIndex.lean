module
public import Lemma.MvPolynomial.EqRothMvHasse_0.RothMvIndex
public import Lemma.MvPolynomial.RothMvHasse_Add.eq.Add_RothMvHasse.MvPolynomialFin.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin MvPolynomial


/--
[rothMvHasse_finset_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {m : ℕ}
-- given
  (s : Finset ι) (i : RothMvIndex m)
  (P : ι → MvPolynomial (Fin m) R) :
-- imply
  rothMvHasse i (∑ a ∈ s, P a) = ∑ a ∈ s, rothMvHasse i (P a) := by
-- proof
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [EqRothMvHasse_0.RothMvIndex]
  | @insert a s ha ih =>
    simp [ha, RothMvHasse_Add.eq.Add_RothMvHasse.MvPolynomialFin.RothMvIndex, ih]


-- created on 2026-10-21
-- updated on 2026-12-07
