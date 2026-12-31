import Lemma.Hyperreal.Eq_0.Infinitesimal
import Def.Function.Type
import Syntax.Term.Pow_Prod
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Lemma.Hyperreal.XEqSumS.of.All_XEq.OrAll_NotInfinite
import Lemma.Hyperreal.XEqDivS.of.XEq.XEq.NotInfinitesimal
import Lemma.Hyperreal.XEq.of.Eq
open Matrix Hyperreal
open scoped Matrix


/-- Entrywise closeness is preserved by row normalization when the reference row
sums are positive. -/
@[path]
private lemma main
  {n m : ℕ}
  {E : ℝ ^ (n × m)}
  {F : ℝ* ^ (n × m)}
-- given
  (h_pos : ∀ i : Fin n, ∑ j : Fin m, E[i][j] > 0)
  (h_F : ∀ (i : Fin n) (j : Fin m), F[i][j] ≈ ↑E[i][j]) :
-- imply
  ∀ (i : Fin n) (j : Fin m), F[i][j] / F[i].sum ≈ ↑(E[i][j] / E[i].sum) := by
-- proof
  intro i j
  have h_sum : ∑ p : Fin m, F[i][p] ≈ ↑(∑ p : Fin m, E[i][p]) := by
    refine (XEqSumS.of.All_XEq.OrAll_NotInfinite (Or.inl (fun p => NotInfinite E[i][p])) (h_F i)).trans (XEq.of.Eq ?_)
    exact (map_sum Hyperreal.coeRingHom.toRingHom E[i] Finset.univ).symm
  rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact XEqDivS.of.XEq.XEq.NotInfinitesimal (mt Eq_0.Infinitesimal (h_pos i).ne') (h_F i j) h_sum


-- created on 2026-12-23
-- updated on 2026-12-31
