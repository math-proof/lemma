module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Topology.InverseLimit
open InverseLimit
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_carrier_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
@[path]
private lemma main
  [Preorder ι]
  {X : ι → Type*}
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
  {x : ∀ i, X i} :
-- imply
  x ∈ carrier f ↔ ∀ ⦃i j : ι⦄ (h : i ≤ j), f h (x j) = x i :=
-- proof
  Iff.rfl


/--
[mem_carrier_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
public abbrev InverseLimit.mem_carrier_iff := @_root_.main


/--
[proj_compat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
@[path]
private lemma proj_compat_path
  [Preorder ι]
  {X : ι → Type*}
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
  {x : ∀ i, X i}
-- given
  (hx : x ∈ carrier f) :
-- imply
  ι⦄ (h : i ≤ j) :
    f h (x j) = x i :=
-- proof
  hx h
variable [∀ i, TopologicalSpace (X i)]


/--
[proj_compat](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
public abbrev InverseLimit.proj_compat := @_root_.proj_compat_path


/--
[isClosed_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
@[path]
private lemma isClosed_carrier_path
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
-- given
  (hf : ∀ ⦃i j : ι⦄ (h : i ≤ j), Continuous (f h)) :
-- imply
  IsClosed (carrier f) := by
-- proof
  have heq : carrier f =
    ⋂ (i : ι) (j : ι) (h : i ≤ j), { x | f h (x j) = x i } := by
    ext x
    simp [carrier]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
    isClosed_eq ((hf h).comp (continuous_apply j)) (continuous_apply i)


/--
[isClosed_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
public abbrev InverseLimit.isClosed_carrier := @_root_.isClosed_carrier_path


/--
[isCompact_carrier](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Topology/InverseLimit.lean)
-/
@[path]
private lemma isCompact_carrier_path
  [Preorder ι]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
  {f : ∀ ⦃i j : ι⦄, i ≤ j → X j → X i}
-- given
  (hf : ∀ ⦃i j : ι⦄ (h : i ≤ j), Continuous (f h)) :
-- imply
  IsCompact (carrier f) :=
-- proof
  (isClosed_carrier_path hf).isCompact


-- created on 2026-10-20
-- updated on 2026-12-30