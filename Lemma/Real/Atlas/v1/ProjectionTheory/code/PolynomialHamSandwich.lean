module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Def.v1.Atlas.ProjectionTheory.code.PolynomialHamSandwich
open MeasureTheory MvPolynomial PolynomialHamSandwich


/--
[signedVol_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/PolynomialHamSandwich.lean)
-/
@[path]
private lemma signedVol_neg_aux
  {d : ℕ}
  {P : MvPolynomial (Fin d) ℝ}
  {U : Set (Fin d → ℝ)} :
-- imply
  signedVol d (-P) U = -signedVol d P U := by
-- proof
  simp only [signedVol, eval_neg, neg_pos, neg_lt_zero, neg_sub]

/--
[bisects_of_signedVol_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/PolynomialHamSandwich.lean)
-/
@[path]
private lemma main
  {d : ℕ}
  {P : MvPolynomial (Fin d) ℝ}
  {U : Set (Fin d → ℝ)}
-- given
  (hU_bounded : Bornology.IsBounded U)
  (h : signedVol d P U = 0) :
-- imply
  Bisects d P U := by
-- proof
  unfold Bisects
  unfold signedVol at h
  exact (ENNReal.toReal_eq_toReal_iff'
    ((Bornology.IsBounded.measure_lt_top (μ := volume)
      (hU_bounded.subset (U.sep_subset _))).ne)
    ((Bornology.IsBounded.measure_lt_top (μ := volume)
      (hU_bounded.subset (U.sep_subset _))).ne)).mp (by linarith)

/--
[combo_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/PolynomialHamSandwich.lean)
-/
@[path]
private lemma combo_ne_zero_aux
  {d m : ℕ}
  {basis : Fin m → MvPolynomial (Fin d) ℝ}
  {v : Fin m → ℝ}
-- given
  (hbasis : LinearIndependent ℝ basis)
  (hv : v ≠ 0) :
-- imply
  ∑ i : Fin m, v[i] • basis[i] ≠ 0 := by
-- proof
  classical
  intro h
  rw [linearIndependent_iff'] at hbasis
  have h' : ∑ i : Fin m, v[i] • basis[i] = 0 := h
  obtain ⟨j, hj⟩ : ∃ j : Fin m, v[j] ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  exact hj (hbasis Finset.univ v h' j (Finset.mem_univ j))

/--
[combo_totalDegree_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/PolynomialHamSandwich.lean)
-/
@[path]
private lemma combo_totalDegree_le_aux
  {d D m : ℕ}
  {basis : Fin m → MvPolynomial (Fin d) ℝ}
  {v : Fin m → ℝ}
-- given
  (hbasis_deg : ∀ i : Fin m, basis[i].totalDegree ≤ D) :
-- imply
  (∑ i : Fin m, v[i] • basis[i]).totalDegree ≤ D :=
-- proof
  le_trans (totalDegree_finsetSum _ _)
    (Finset.sup_le (fun i _ => le_trans (totalDegree_smul_le _ _) (hbasis_deg i)))

/--
[sphere_vec_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/PolynomialHamSandwich.lean)
-/
@[path]
private lemma sphere_vec_ne_zero_aux
  {n : ℕ}
  {x : ↥(BorsukUlam.Sphere n)} :
-- imply
  (fun i => (x : EuclideanSpace ℝ (Fin (n + 1))) i) ≠ 0 := by
-- proof
  intro h
  have hx := x.property
  simp only [BorsukUlam.Sphere, Metric.mem_sphere, dist_zero_right] at hx
  have : (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by ext i; exact congr_fun h i
  rw [this, norm_zero] at hx; exact one_ne_zero hx.symm
-- The space of polynomials in `d` variables of total degree at most `D` has
-- dimension `binom(D + d, d)`; in particular it admits a linearly independent
-- family of that size all of whose elements have total degree `≤ D`.


-- created on 2026-10-23
-- updated on 2026-12-06
