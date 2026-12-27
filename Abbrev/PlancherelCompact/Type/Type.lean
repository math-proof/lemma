module
public import Mathlib
@[expose] public section


namespace PlancherelCompact

/-- Alias: ContinuousMap notation C(G, R) is Mathlib; exposed for atlas wrappers. -/
abbrev ContMapReal (G : Type*) [TopologicalSpace G] := C(G, ℝ)

abbrev ContMapComplex (G : Type*) [TopologicalSpace G] := C(G, ℂ)

end PlancherelCompact
