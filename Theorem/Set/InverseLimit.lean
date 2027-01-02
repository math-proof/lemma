module
public import Mathlib
public import Def.Topology.InverseLimit
public section
open InverseLimit


namespace InverseLimit

/--
[mem_carrier_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
theorem mem_carrier_iff
  [Preorder ι]
  {X : ι → Type*}
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
  {x : ∀ i, X i} :
-- imply
  x ∈ carrier f ↔ ∀ ⦃i j : ι⦄ (h : i ≤ j), f h (x j) = x i :=
-- proof
  Iff.rfl

end InverseLimit

namespace InverseLimit

/--
[proj_compat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
theorem proj_compat
  [Preorder ι]
  {X : ι → Type*}
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
  {x : ∀ i, X i}
  ⦃i j : ι⦄
-- given
  (h_x : x ∈ carrier f)
  (h : i ≤ j) :
-- imply
  f h (x j) = x i :=
-- proof
  h_x h

end InverseLimit

namespace InverseLimit

/--
[isClosed_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
theorem isClosed_carrier
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
-- given
  (h_f : ∀ ⦃i j : ι⦄ (h : i ≤ j), Continuous (f h)) :
-- imply
  IsClosed (carrier f) := by
-- proof
  have heq : carrier f =
    ⋂ (i : ι) (j : ι) (h : i ≤ j), { x | f h (x j) = x i } := by
    ext x
    simp [carrier]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((h_f h).comp (continuous_apply j)) (continuous_apply i)

end InverseLimit

namespace InverseLimit

/--
[isCompact_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
theorem isCompact_carrier
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
-- given
  (h_f : ∀ ⦃i j : ι⦄ (h : i ≤ j), Continuous (f h)) :
-- imply
  IsCompact (carrier f) :=
-- proof
  (isClosed_carrier h_f).isCompact

end InverseLimit


-- created on 2026-10-20
-- updated on 2027-01-01
