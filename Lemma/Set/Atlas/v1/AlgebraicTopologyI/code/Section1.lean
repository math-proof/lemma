module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
open AlgebraicTopologyI Finset AlgebraicTopology CategoryTheory
public section


/--
[singularChainsZ_neg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section1.lean)
-/
@[path]
private lemma main
  [TopologicalSpace X]
  {n : ℤ}
-- given
  (hn : n < 0) :
-- imply
  SingularChainsZ n X = PUnit := by
-- proof
  simp [SingularChainsZ, show ¬(n ≥ 0) from not_le.mpr hn]

/--
[singular_d_comp_d](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section1.lean)
-/
@[path]
private lemma singular_d_comp_d_aux
  {X : TopCat.{0}}
  {i j k : ℕ} :
-- imply
  (singularChainComplexZ X).d i j ≫ (singularChainComplexZ X).d j k = 0 :=
-- proof
  (singularChainComplexZ X).d_comp_d i j k

/--
[singularHomologyGroup_eq_homology](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section1.lean)
-/
@[path]
private lemma singularHomologyGroup_eq_homology_aux
  {X : Type} [TopologicalSpace X]
  {n : ℕ} :
-- imply
  SingularHomologyGroup n X = (singularChainComplexZ (TopCat.of X)).homology n :=
-- proof
  rfl


lemma AlgebraicTopologyI.singularChainsZ_neg
  [TopologicalSpace X]
  {n : ℤ}
-- given
  (hn : n < 0) :
-- imply
  SingularChainsZ n X = PUnit :=
-- proof
  main hn


lemma AlgebraicTopologyI.singular_d_comp_d
  {X : TopCat.{0}}
  {i j k : ℕ} :
-- imply
  (singularChainComplexZ X).d i j ≫ (singularChainComplexZ X).d j k = 0 :=
-- proof
  singular_d_comp_d_aux


lemma AlgebraicTopologyI.singularHomologyGroup_eq_homology
  {X : Type} [TopologicalSpace X]
  {n : ℕ} :
-- imply
  SingularHomologyGroup n X = (singularChainComplexZ (TopCat.of X)).homology n :=
-- proof
  singularHomologyGroup_eq_homology_aux


-- created on 2026-10-23
