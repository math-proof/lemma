module
public import Lemma.Fin.RothDegreeBound
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {m : ℕ} {s : Finset J} {P : J → MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
-- given
  (h_P : ∀ j ∈ s, rothDegreeBound (P j) r) :
-- imply
  rothDegreeBound (∏ j ∈ s, P j) (fun h ↦ s.card * r[(h : ℕ)]'(h.isLt)) := by
-- proof
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i hi h
    simp only [Finset.card_empty, zero_mul]
    rw [Finset.prod_empty, MvPolynomial.support_one] at hi
    rw [Finset.mem_singleton.mp hi]
    simp
  | @insert j s hjs ih =>
    rw [Finset.prod_insert hjs]
    have hmul := RothDegreeBound
      (h_P j (Finset.mem_insert_self _ _))
      (ih fun t ht ↦ h_P t (Finset.mem_insert_of_mem ht))
    simpa [Finset.card_insert_of_notMem hjs, Nat.add_mul, add_comm,
      GetElem.getElem, Fin.eta] using hmul


-- created on 2026-10-21
-- updated on 2026-11-29
