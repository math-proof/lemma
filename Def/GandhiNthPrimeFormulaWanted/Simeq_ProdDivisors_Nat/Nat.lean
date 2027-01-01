module
public import Theorem.NumberTheory.PrimeCounting.GandhiNthPrimeFormula
@[expose] public section


/-- The equivalence between the sigma of fibers and the product. -/
def MathlibExt.NumberTheory.PrimeCounting.GandhiNthPrimeFormulaWanted.gandhiEquiv (P : ℕ) : (Σ m : ℕ, ↥(gandhiFiber P m)) ≃ (↥P.divisors × ℕ) where
  toFun q := q.2.1
  invFun p := ⟨p.1.1 * (p.2 + 1), ⟨p, gandhiFiber_self_mem P p⟩⟩
  left_inv := by
    rintro ⟨m, p, hpm⟩
    rcases eq_or_ne m 0 with rfl | hm
    · have hS : gandhiFiber P 0 = ∅ := by simp [gandhiFiber]
      rw [hS] at hpm
      exact (Finset.notMem_empty p hpm).elim
    · have hFm : p.1.1 * (p.2 + 1) = m := gandhiFiber_proj P m hm p hpm
      subst hFm
      rfl
  right_inv := fun p => rfl
