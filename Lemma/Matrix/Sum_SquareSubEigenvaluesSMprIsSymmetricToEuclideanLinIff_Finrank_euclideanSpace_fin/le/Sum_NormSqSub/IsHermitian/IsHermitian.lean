import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.InnerProductSpace.HoffmanWielandt
import Notation.Algebra.Power
import Syntax.LinearAlgebra.Matrix.Pow


/--
[HoffmanWielandt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/InnerProductSpace/HoffmanWielandt.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {A B : ℂ ^ [n, n]}
-- given
  (h_A : A.IsHermitian)
  (h_B : B.IsHermitian) :
-- imply
  ∑ i : Fin n, ((Matrix.isSymmetric_toEuclideanLin_iff.mpr h_A).eigenvalues finrank_euclideanSpace_fin i - (Matrix.isSymmetric_toEuclideanLin_iff.mpr h_B).eigenvalues finrank_euclideanSpace_fin i)² ≤
    ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A i j - B i j) := by
-- proof
  apply InnerProductSpace.HoffmanWielandtWanted.hoffman_wielandt_hermitian A B h_A h_B


-- created on 2026-10-10
-- updated on 2026-12-17
