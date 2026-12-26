module
public import Structure.v1.Atlas.DifferentialAnalysis.code.CompactSobolevEmbedding.Part2
@[expose] public section


namespace SchwartzWeightedSobolev

/-- Coercion that lets an element of `MemAllWeightedSobolev n` be applied as
a function `EuclideanSpace ℝ (Fin n) → ℂ`. -/
instance {n : ℕ} : CoeFun (MemAllWeightedSobolev n)
    (fun _ => EuclideanSpace ℝ (Fin n) → ℂ) :=
  ⟨MemAllWeightedSobolev.toFun⟩

end SchwartzWeightedSobolev
