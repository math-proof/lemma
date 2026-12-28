/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section32.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section30.Part4
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section30
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section32
@[expose] public section
open Set Function


namespace OrientationTheorem

variable {M : Type*} [TopologicalSpace M]
/-- Abstract data of the relative Mayer–Vietoris long exact sequences in
all degrees together with the section-sequence and compatibility
conditions, packaged so that `MayerVietorisLadder.ofExactSequences` can
be invoked from a single bundle. -/
structure RelativeMVSequenceData
    {M : Type*} [TopologicalSpace M]
    (n : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (Hrel : ℕ → Set M → Type*)
    [∀ q K, AddCommGroup (Hrel q K)]
    (Γsec : Set M → Type*)
    [∀ K, AddCommGroup (Γsec K)]
    (jMap : (K : Set M) → Hrel n K →+ Γsec K)
    (A B : Set M) where
  mvα_q : ∀ q, Hrel q (A ∪ B) →+ Hrel q A × Hrel q B
  mvβ_q : ∀ q, Hrel q A × Hrel q B →+ Hrel q (A ∩ B)
  mvδ_q : ∀ q, Hrel (q + 1) (A ∩ B) →+ Hrel q (A ∪ B)
  mv_exact_δα : ∀ q, Exact (mvδ_q q) (mvα_q q)
  mv_exact_αβ : ∀ q, Exact (mvα_q q) (mvβ_q q)
  secα : Γsec (A ∪ B) →+ Γsec A × Γsec B
  secβ : Γsec A × Γsec B →+ Γsec (A ∩ B)
  sec_inj : ∀ x, secα x = 0 → x = 0
  sec_exact : Exact secα secβ
  comm_α : secα.comp (jMap (A ∪ B)) =
    (AddMonoidHom.prodMap (jMap A) (jMap B)).comp (mvα_q n)
  comm_β : secβ.comp (AddMonoidHom.prodMap (jMap A) (jMap B)) =
    (jMap (A ∩ B)).comp (mvβ_q n)

end OrientationTheorem
