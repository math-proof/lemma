module
public import Def.Determinants.OplusFinCard_SimeqFinS.FinsetFin
@[expose] public section


namespace AlgebraicCombinatorics.Determinants

/-- Cast version of sortEquivPQ for when we need matching domain types. -/
noncomputable def sortEquivPQ_cast {m : ℕ} (Q : Finset (Fin m)) (k : ℕ) (hk : Q.card = k) : 
    Fin k ⊕ Fin (m - k) ≃ Fin m :=
  (Equiv.sumCongr (finCongr hk.symm) (finCongr (by omega))).trans (sortEquivPQ Q)

end AlgebraicCombinatorics.Determinants
