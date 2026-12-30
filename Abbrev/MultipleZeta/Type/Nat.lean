module
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
@[expose] public section


namespace MetaMathlibExt.MultipleZeta

/-- Weakly decreasing tuples `m₀ ≥ m₁ ≥ ⋯` of positive natural numbers.
Source: arXiv:2307.09867, lines 61–65, and arXiv:2309.07569v2, lines 84–87. -/
abbrev WeaklyDecreasingTuple (depth : ℕ) :=
  {m : Fin depth → PNat // Antitone m}

end MetaMathlibExt.MultipleZeta
