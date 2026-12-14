module
public import Lemma.Fin.CoeffCoeffRothLastEquiv.eq.CoeffRothLastIndex.of.RothMvIndex
public import Lemma.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndexCastSucc.of.RothMvIndex
public import Lemma.Fin.EqRothLastIndex_Last.of.RothMvIndex
public import Lemma.Nat.RothLastIndex.eq.AddRothSLastIndex.of.RothMvIndex
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MathlibExt.NumberTheory.RothAuxiliary Polynomial Nat Fin


public abbrev equivMapDomain_symm := @EqEquivMapDomain_EquivMapDomainSymm

public abbrev lastIndex_castSucc := @EqRothLastIndexCastSucc.of.RothMvIndex

public abbrev lastIndex_last := @EqRothLastIndex_Last.of.RothMvIndex

public abbrev lastEquiv_coeff_coeff :=
  @CoeffCoeffRothLastEquiv.eq.CoeffRothLastIndex.of.RothMvIndex

public abbrev mvHasse_coeff :=
  @CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex

public abbrev lastIndex_add
  {n : ℕ}
  (i j : RothMvIndex n)
  (a b : ℕ) :
    rothLastIndex (i + j) (a + b) = rothLastIndex i a + rothLastIndex j b := by
  simpa [rothLastIndex] using
    RothLastIndex.eq.AddRothSLastIndex.of.RothMvIndex i j a b

/--
[rothLastEquiv_hasse_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  {n : ℕ}
-- given
  (P : MvPolynomial (Fin (n + 1)) R)
  (i : RothMvIndex n)
  (a b : ℕ) :
-- imply
  (rothLastEquiv R n (rothMvHasse (rothLastIndex i a) P)).coeff b =
    rothMvHasse i ((hasseDeriv a (rothLastEquiv R n P)).coeff b) := by
-- proof
  ext j
  rw [lastEquiv_coeff_coeff, mvHasse_coeff, mvHasse_coeff,
    hasseDeriv_coeff, ← MvPolynomial.C_eq_coe_nat,
    MvPolynomial.coeff_C_mul, lastEquiv_coeff_coeff]
  rw [Fin.prod_univ_castSucc]
  simp only [lastIndex_add, lastIndex_castSucc, lastIndex_last,
    Finsupp.add_apply]
  ring


-- created on 2026-10-21
-- updated on 2026-12-14
