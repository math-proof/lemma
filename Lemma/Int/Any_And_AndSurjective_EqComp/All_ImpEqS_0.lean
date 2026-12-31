import Initialize.Tactic.Attr.Basic


/--
[CerednikDrinfeld_exists_torsionFree_surjective_comp_eq](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_CerednikDrinfeld_exists_torsionFree_surjective_comp_eq.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  {S B : Type} [CommRing S] [CommRing B]
-- given
  (h : S →+* B)
  (h₀ : ∀ s : S, (p : S) * s = 0 → s = 0) :
-- imply
  ∃ (T : Type) (_ : CommRing T) (i : S →+* T) (q : T →+* B),
      (∀ t : T, (p : T) * t = 0 → t = 0) ∧ Function.Surjective q ∧ q.comp i = h := by
-- proof
  classical
  refine ⟨MvPolynomial B S, inferInstance, MvPolynomial.C, MvPolynomial.eval₂Hom h id, ?_, ?_, ?_⟩
  · intro t ht
    have hC : (p : MvPolynomial B S) = MvPolynomial.C (p : S) := by simp
    rw [hC, MvPolynomial.C_mul'] at ht
    refine AddMonoidAlgebra.ext ?_
    ext m
    have hm := congrArg (MvPolynomial.coeffAddMonoidHom m) ht
    simpa [MvPolynomial.coeff_smul, smul_eq_mul] using h₀ _ hm
  · intro b
    exact ⟨MvPolynomial.X b, by simp⟩
  · ext s
    simp


-- created on 2026-10-05
-- updated on 2026-12-31
