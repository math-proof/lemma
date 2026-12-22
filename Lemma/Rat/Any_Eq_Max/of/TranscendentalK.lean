import Mathlib
import Initialize.Tactic.Attr.Basic
import Lemma.Valuation.DivisorClassGroup


namespace Definitions
end Definitions
open Definitions
open AlgebraicCurve Valuation


/--
[AlgebraicCurve_exists_divisor_eq_max_ord_sub_algebraMap](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicCurve_exists_divisor_eq_max_ord_sub_algebraMap.lean)
-/
@[path]
private lemma main
  [Field K] [Field F] [Algebra K F] [HasPrincipalDivisors K F]
  {x : F}
  {a : K}
-- given
  (hx : Transcendental K x) :
-- imply
  ∃ D : Divisor K F, ∀ v : Place K F, D v = max 0 (v.ord (x - algebraMap K F a)) := by
-- proof
  classical
    have hxa : x - algebraMap K F a ≠ 0 := by
      intro h
      apply hx
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap a
    obtain ⟨P, hP, -⟩ := HasPrincipalDivisors.exists_divisor (K := K) (x - algebraMap K F a) hxa
    exact ⟨P.mapRange (fun n => max 0 n) (by simp), fun v => by rw [Finsupp.mapRange_apply, hP v]⟩


-- created on 2026-10-24
-- updated on 2026-12-22
