module
public import Mathlib.Analysis.Normed.Lp.lpSpace
@[expose] public section


namespace SphereInfty

/-- The Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ of square-summable
sequences of real numbers. This serves as the ambient space for the model of
$\mathbb{R}^{\infty}$ and $S^{\infty}$ used below. -/
abbrev l2 := ↥(lp (fun _ : ℕ => ℝ) 2)

end SphereInfty
