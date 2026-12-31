import Lemma.Hyperreal.InfinitesimalSub.of.XEq.NotInfinite
open Hyperreal


/--
Strict order is detected by the real parts: if \( x \approx r \) and \( y \approx s \) for reals \( r < s \), then \( x < y \).
-/
@[path]
private lemma main
  {x y : ℝ*}
  {r s : ℝ}
-- given
  (h_x : x ≈ (r : ℝ*))
  (h_y : y ≈ (s : ℝ*))
  (h : r < s) :
-- imply
  x < y := by
-- proof
  have h_ni : ∀ t : ℝ, ¬ (((t : ℝ) : ℝ*) → ∞) := fun t => not_lt.mpr (Hyperreal.archimedeanClassMk_coe_nonneg t)
  have hx' := InfinitesimalSub.of.XEq.NotInfinite (h_ni r) h_x.symm
  have hy' := InfinitesimalSub.of.XEq.NotInfinite (h_ni s) h_y.symm
  have hδ : (0 : ℝ) < (s - r) / 2 := by linarith
  have h1 := (Infinitesimal.is.All_LtAbs _).mp hx' ⟨(s - r) / 2, hδ⟩
  have h2 := (Infinitesimal.is.All_LtAbs _).mp hy' ⟨(s - r) / 2, hδ⟩
  have h1x := (abs_lt.mp h1).1
  have h2y := (abs_lt.mp h2).2
  push_cast at h1x h2y
  linarith [h]


-- created on 2026-10-01
-- updated on 2027-01-01
