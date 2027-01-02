module
public import Mathlib
@[expose] public section


/-- A version of {name}`EuclideanSpace` suitable for this text. -/
noncomputable abbrev EuclideanSpace' (n: ℕ) := EuclideanSpace ℝ (Fin n)
