import Lemma.Random.SatisfiesLDP_EmpiricalMeanLawPi_CramerRateFromSanov.of.All_BddAbove.HasFiniteMGF
import Syntax.Order.Sup
open MeasureTheory ProbabilityMeasure Random Set
open scoped ENNReal Topology InnerProductSpace


/--
Cramér's theorem for empirical means of independent, identically distributed vectors.
The proof identifies the rate obtained from Sanov's theorem with the convex
conjugate of the log moment-generating function. Finiteness of this conjugate
at every point is an additional hypothesis. For example, a point mass has a
finite moment-generating function everywhere, but its rate is infinite away
from its support.
-/
@[path]
private lemma main
  {d : ℕ}
  {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
-- given
  (hMGF : HasFiniteMGF μ₀)
  (hbdd : ∀ y : EuclideanSpace ℝ (Fin d),
    sup[t : EuclideanSpace ℝ (Fin d)] ⟪t, y⟫_ℝ - logMGFVec (fun x : EuclideanSpace ℝ (Fin d) => x) μ₀ t < ∞) :
-- imply
  SatisfiesLDP (fun n => empiricalMeanLawPi μ₀ n)
    (cramerRateFunction (fun x : EuclideanSpace ℝ (Fin d) => x) μ₀) := by
-- proof
  apply
    (SatisfiesLDP_EmpiricalMeanLawPi_CramerRateFromSanov.of.All_BddAbove.HasFiniteMGF
      hMGF hbdd).congr_rate
    (cramerRateFromSanov_eq_cramerRateFunction_of_tiltCover_no_hid μ₀ hMGF
      (TiltCover_of_HasFiniteMGF_of_forall_bddAbove μ₀ hMGF hbdd) hbdd)
    (lowerSemicontinuous_cramerRateFunction_of_HasFiniteMGF μ₀ hMGF hbdd)


-- created on 2026-11-03
-- updated on 2026-12-23
