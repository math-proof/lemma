module
public import Lemma.MvPolynomial.RothKroneckerBounded_Sum.All_RothKroneckerBounded
public import Lemma.MvPolynomial.NeRothKronecker.Ne_0.Lt1
open MathlibExt.NumberTheory.RothAuxiliary Fin MvPolynomial


@[path]
private lemma main
  [Field K]
  {m k D : ℕ}
  {f : Fin k → MvPolynomial (Fin m) K}
-- given
  (h₀ : D > 1)
  (h₁ : LinearIndependent K f)
  (h₂ : ∀ j : Fin k, rothKroneckerBounded D f[j]) :
-- imply
  LinearIndependent K (fun j : Fin k ↦ rothKronecker D f[j]) := by
-- proof
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let P := ∑ a : Fin k, c a • f[a]
  have hmap : rothKronecker D P = 0 := by
    dsimp [P]
    rw [map_sum]
    simpa [Algebra.smul_def, rothKronecker] using hc
  have hPb : rothKroneckerBounded D P := by
    dsimp [P]
    apply RothKroneckerBounded_Sum.All_RothKroneckerBounded (s := Finset.univ)
    intro a _ i hi h
    if hca : c a = 0 then
      simp [hca] at hi
    else
      refine h₂ a i ?_ h
      simpa [MvPolynomial.support_smul_eq hca] using hi
  apply Fintype.linearIndependent_iff.mp h₁ c _ j
  by_contra hP
  exact NeRothKronecker.Ne_0.Lt1 h₀ hP hPb hmap


-- created on 2026-10-21
-- updated on 2026-12-20
